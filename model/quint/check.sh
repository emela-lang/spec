#!/bin/bash
# Checks the model with TLC, in every state that the given sizes allow.
#
#   ./check.sh          every line of the first table below, in one or two minutes
#   ./check.sh m_       the lines that contain `m_`
#   ./check.sh find     the sentences that do not hold (scenarios.qnt has them step by step)
#   ./check.sh big      the largest sizes, which the first form leaves out
#
# QUINT is the command that runs Quint, JOBS the number of checks at a time.
cd "$(dirname "$0")" || exit 1
QUINT=${QUINT:-npx --yes @informalsystems/quint@0.35.1}
JOBS=${JOBS:-4}
ALL='with escape attempt group start join host fail panic'

# expected | switches | OPS | tasks | groups | frames | provide | invariant | operations
TABLE="
ok   |                            | 6 | 4 | 3 | 4 | false | safe                     | $ALL
ok   |                            | 9 | 4 | 2 | 3 | false | safe                     | with group start join fail
ok   |                            | 9 | 3 | 2 | 2 | false | safe                     | escape group start host fail
ok   |                            | 5 | 3 | 2 | 4 | true  | safe                     | $ALL
ok   |                            | 7 | 4 | 2 | 4 | true  | safe                     | group start join host fail
fails| m_no_wait                  | 4 | 3 | 2 | 3 | false | noTaskOutlivesItsWith    | $ALL
fails| m_tasks_left_run           | 5 | 3 | 2 | 3 | false | tasksOfClosedGroupUnwind | $ALL
fails| m_siblings_run             | 6 | 3 | 2 | 3 | false | tasksOfClosedGroupUnwind | $ALL
fails| m_body_not_told            | 6 | 3 | 2 | 3 | false | bodyOfFailedGroupUnwinds | $ALL
fails| m_last_failure             | 7 | 3 | 1 | 2 | false | firstFailureIsResult     | group start host fail
fails| m_release_interrupted      | 6 | 3 | 2 | 3 | false | releaseNotInterrupted    | $ALL
fails| m_answer_lost              | 6 | 3 | 2 | 3 | false | answerNotLost            | $ALL
fails| m_start_on_closed          | 6 | 3 | 2 | 3 | false | noStartAfterClose        | $ALL
fails| m_interrupted_once         | 9 | 3 | 2 | 2 | false | interruptionContinues    | escape group start host fail
fails| m_escape_receives_delivery | 6 | 3 | 2 | 3 | false | interruptionNotReceived  | $ALL
fails| m_runs_f                   | 5 | 3 | 2 | 3 | false | interruptedBeforeRunning | $ALL
fails| m_skip_release             | 4 | 3 | 2 | 3 | false | everyWithReleased        | $ALL
fails| r_release_holds_all        | 6 | 3 | 2 | 3 | false | bodyOfFailedGroupUnwinds | $ALL
fails| r_failure_enters_release   | 6 | 3 | 2 | 3 | false | releaseNotInterrupted    | $ALL
fails| r_join_unwinds             | 9 | 4 | 2 | 3 | false | interruptedOnlyByGroup   | with group start join fail
ok   | r_join_unwinds             | 9 | 4 | 2 | 3 | false | noHang                   | with group start join fail
ok   | r_join_interrupts          | 6 | 4 | 3 | 4 | false | safeProposed             | $ALL
ok   | r_join_interrupts          | 9 | 4 | 2 | 3 | false | safeProposed             | with group start join fail
ok   | r_join_interrupts          | 9 | 5 | 3 | 3 | false | safeProposed             | group start join fail
ok   | r_join_interrupts          | 7 | 4 | 2 | 4 | true  | safeProposed             | group start join host fail
ok   | r_fail_dropped_outside     | 9 | 3 | 2 | 2 | false | outsideNotReplacedByFail | escape group start host fail
ok   | r_ready_first              | 6 | 4 | 2 | 3 | false | safe                     | $ALL
ok   | r_task_failure_over_body   | 6 | 4 | 2 | 3 | false | safe                     | $ALL
"
FIND="
fails|                            | 7 | 4 | 2 | 3 | false | joinHasValue             | group start join fail
fails|                            | 8 | 3 | 2 | 3 | false | noHang                   | with group start join fail
fails|                            | 6 | 3 | 1 | 2 | false | releaseNotCut            | $ALL
fails|                            | 6 | 3 | 1 | 2 | false | valueAfterFailure        | $ALL
fails|                            | 7 | 3 | 1 | 2 | false | valueKeptFromLateFail    | $ALL
fails|                            | 9 | 3 | 2 | 2 | false | outsideNotReplacedByFail | escape group start host fail
fails|                            | 6 | 3 | 2 | 4 | true  | releaseNotCut            | $ALL
fails|                            | 7 | 3 | 2 | 4 | true  | noHang                   | group start join fail
"
BIG="
ok   |                            | 8 | 4 | 3 | 4 | false | safe                     | $ALL
ok   |                            | 6 | 3 | 2 | 4 | true  | safe                     | $ALL
ok   | r_join_interrupts          | 8 | 4 | 3 | 4 | false | safeProposed             | $ALL
"
case $1 in
  find) TABLE=$FIND; shift ;;
  big) TABLE=$BIG; shift ;;
esac

quoted() { local out= w; for w in $1; do out="$out${out:+, }\"$w\""; done; echo "$out"; }

check() { # line, port
  IFS='|' read -r want sw ops tasks groups frames provide inv kinds <<<"$1"
  local dir out got
  dir=$(mktemp -d) && cp tasks.qnt "$dir"
  cat > "$dir/instance.qnt" <<QNT
module instance {
  import tasks(V = Set($(quoted "$sw")), MAXT = $tasks, MAXG = $groups, MAXD = $frames,
    OPS = $ops, PROVIDE = $provide, KINDS = Set($(quoted "$kinds"))).* from "./tasks"
}
QNT
  out=$(cd "$dir" && $QUINT verify instance.qnt --main instance --backend tlc \
    --invariant $inv --verbosity 3 --server-endpoint "localhost:$2" 2>&1)
  case $out in
    *"No violation found"*) got=ok ;;
    *"[violation]"*) got=fails ;;
    *) got=error ;;
  esac
  local mark=PASS; [ "$got" = "${want// /}" ] || mark=FAIL
  printf '%s  %-5s %-27s%-26s %s operations, %s states\n' $mark $got "${sw// /}" ${inv// /} \
    ${ops// /} "$(grep -aoE '[0-9]+ distinct' <<<"$out" | tail -1 | cut -d' ' -f1)"
  [ $mark = PASS ] || { echo "$out" | tail -5; }
  rm -rf "$dir"
}

# Once before the parallel runs: npx installs Quint on first use.
$QUINT --version > /dev/null || exit 1
port=$((20000 + RANDOM % 20000))
results=$(while IFS= read -r line; do
  [ -n "$line" ] || continue
  while [ "$(jobs -rp | wc -l)" -ge "$JOBS" ]; do sleep 0.2; done
  port=$((port + 1)); check "$line" $port &
done < <(grep -F -- "${1:-|}" <<<"$TABLE"); wait)
echo "$results"
! grep -q '^FAIL' <<<"$results"

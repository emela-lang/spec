#!/bin/bash
# Checks the model with TLC, in every state that the given sizes allow.
#
#   ./check.sh          every line of the first table below, in a few minutes
#   ./check.sh m_       the lines that contain `m_`
#   ./check.sh find     the sentences that do not hold (scenarios.qnt has them step by step)
#   ./check.sh big      the largest sizes, which the first form leaves out
#
# QUINT is the command that runs Quint, JOBS the number of checks at a time.
cd "$(dirname "$0")" || exit 1
QUINT=${QUINT:-npx --yes @informalsystems/quint@0.35.1}
JOBS=${JOBS:-4}
ALL='with escape attempt group start join host fail panic'
BG='background group start host fail panic'
GEN='generator group start next yield host fail'
DRAFTS='r_join_interrupts r_first_failure r_background_reports'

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
ok   |                            | 6 | 4 | 2 | 3 | false | safe                     | $BG
ok   |                            | 6 | 4 | 2 | 3 | false | safe                     | $GEN
fails| m_not_passed_on            | 7 | 4 | 2 | 2 | false | backgroundPassesOn       | background group start host fail
fails| m_background_interrupts    | 5 | 3 | 2 | 2 | false | interruptedOnlyByGroup   | background start host
fails| m_late_start_runs          | 7 | 4 | 2 | 3 | false | lateStartDoesNotRun      | background group start host fail
ok   |                            | 9 | 4 | 2 | 2 | false | safe                     | group start join host
ok   |                            | 7 | 3 | 2 | 3 | false | safe                     | group start host fail panic
ok   |                            | 7 | 2 | 1 | 3 | false | safe                     | with attempt group start host panic
fails| m_answered_first           | 6 | 3 | 1 | 2 | false | tasksRunInOrder          | group start host
fails| m_started_first            | 6 | 4 | 2 | 2 | false | tasksRunInOrder          | group start host
fails| m_body_first               | 6 | 3 | 1 | 2 | false | interruptedInOrder       | group start host fail
fails| m_joiners_by_start         | 8 | 3 | 2 | 2 | false | joinersInOrder           | group start join host
fails| m_release_defect_lost      | 4 | 3 | 2 | 3 | false | releaseDefectIsResult    | $ALL
fails| m_last_defect              | 4 | 3 | 2 | 3 | false | releaseDefectIsResult    | $ALL
fails| m_task_defect_lost         | 7 | 3 | 2 | 3 | false | taskDefectIsResult       | group start host fail panic
fails| m_attempt_in_unwinding     | 7 | 2 | 1 | 3 | false | attemptNotInUnwinding    | with attempt group start host panic
fails| m_failure_lost             | 4 | 3 | 2 | 3 | false | resultIsBody             | $ALL
fails| m_release_can_fail         | 4 | 3 | 2 | 3 | false | releaseDoesNotFail       | $ALL
fails| m_background_closes        | 5 | 3 | 1 | 2 | false | backgroundStarts         | background start host
fails| m_captures_inside          | 4 | 3 | 2 | 3 | false | resourcesOutliveTasks    | $ALL
fails| m_no_wait                  | 4 | 3 | 2 | 3 | false | resourcesOutliveTasks    | $ALL
fails| m_no_wait                  | 4 | 3 | 2 | 3 | false | groupsOutliveTasks       | $ALL
fails| m_any_group                | 4 | 3 | 2 | 3 | false | groupsOutliveTasks       | $ALL
fails| m_any_group                | 8 | 3 | 3 | 3 | false | resultsInReach           | with group start host
fails| r_release_holds_all        | 6 | 3 | 2 | 3 | false | bodyOfFailedGroupUnwinds | $ALL
fails| r_failure_enters_release   | 6 | 3 | 2 | 3 | false | releaseNotInterrupted    | $ALL
fails| r_background_reports       | 7 | 3 | 2 | 2 | false | interruptedNotReported   | background group start host fail
fails| r_join_unwinds             | 9 | 4 | 2 | 3 | false | interruptedOnlyByGroup   | with group start join fail
ok   | r_join_unwinds             | 9 | 4 | 2 | 3 | false | noHang                   | with group start join fail
ok   | r_join_interrupts          | 6 | 4 | 3 | 4 | false | safeProposed             | $ALL
ok   | r_join_interrupts          | 9 | 4 | 2 | 3 | false | safeProposed             | with group start join fail
ok   | r_join_interrupts          | 9 | 5 | 3 | 3 | false | safeProposed             | group start join fail
ok   | r_join_interrupts          | 7 | 4 | 2 | 4 | true  | safeProposed             | group start join host fail
ok   | r_fail_dropped_outside     | 9 | 3 | 2 | 2 | false | outsideNotReplacedByFail | escape group start host fail
ok   | r_ready_first              | 6 | 4 | 2 | 3 | false | safe                     | $ALL
ok   | r_task_failure_over_body   | 6 | 4 | 2 | 3 | false | safe                     | $ALL
ok   | r_join_interrupts          | 7 | 4 | 2 | 3 | false | safeProposed             | generator group start join next fail with
ok   | r_join_interrupts          | 7 | 4 | 2 | 3 | false | safeProposed             | background group start join fail with
ok   | $DRAFTS | 6 | 4 | 2 | 3 | false | safeDrafts | $BG with
ok   | $DRAFTS | 6 | 4 | 2 | 3 | false | safeDrafts | $GEN join
"
FIND="
fails|                            | 8 | 4 | 2 | 3 | false | noHang                   | generator group start join next fail with
fails|                            | 7 | 4 | 2 | 2 | false | backgroundDefectReported | background group start host panic
fails|                            | 8 | 4 | 2 | 2 | false | onFailureDefectIsResult  | background group start host fail panic
fails|                            | 8 | 3 | 1 | 2 | false | firstOfAllIsResult       | group start host fail panic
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
ok   | r_join_interrupts          | 8 | 4 | 2 | 3 | false | safeProposed             | generator group start join next fail with
ok   | r_join_interrupts          | 8 | 4 | 2 | 3 | false | safeProposed             | background group start join fail with
ok   |                            | 7 | 4 | 2 | 3 | false | safe                     | $BG
ok   |                            | 7 | 4 | 2 | 3 | false | safe                     | $GEN
ok   |                            | 5 | 4 | 3 | 4 | false | safe                     | $ALL background generator next yield
ok   | $DRAFTS | 7 | 4 | 2 | 3 | false | safeDrafts | $ALL
ok   | $DRAFTS | 8 | 4 | 2 | 2 | false | safeDrafts | $BG
ok   | $DRAFTS | 7 | 4 | 2 | 3 | false | safeDrafts | $GEN join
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
  printf '%s  %-5s %-26s %-26s %s operations, %s states\n' $mark $got "$(echo $sw)" ${inv// /} \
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

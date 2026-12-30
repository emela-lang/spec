#!/usr/bin/env python3
"""Says which sections of spec/ that model/ has rules of (model/sections.txt) differ between two
commits. It never fails for a difference: it writes a notice at each section, and a summary.

    .github/scripts/model-sections.py <base> <head>
"""
import os
import re
import subprocess
import sys

HEADING = re.compile(r"^#+ .*`\[([a-z][a-z0-9.-]*)\]`\s*$")
LIST = "model/sections.txt"


def git(*args):
    return subprocess.run(["git", *args], check=True, capture_output=True, text=True).stdout


def sections(commit):
    """section -> (file, line of the heading, its text without the sections inside it)"""
    found = {}
    for path in git("ls-tree", "-r", "--name-only", commit, "spec").splitlines():
        if not path.endswith(".md") or path == "spec/history.md":
            continue
        name, fence = None, False
        for number, line in enumerate(git("show", f"{commit}:{path}").splitlines(), 1):
            if line.lstrip().startswith("```"):
                fence = not fence
            heading = None if fence else HEADING.match(line)
            if heading:
                name = heading.group(1)
                found[name] = (path, number, [])
            elif name and line.strip():
                found[name][2].append(line.rstrip())
    return found


def main(base, head):
    rows = [line.split(None, 1) for line in git("show", f"{head}:{LIST}").splitlines()
            if line.strip() and not line.startswith("#")]
    old, new = sections(base), sections(head)
    out = []
    for name, files in rows:
        if name not in new:
            print(f"::warning file={LIST}::[{name}] is not a section of spec/")
            out.append(f"- `[{name}]` is not a section of `spec/` any more: {files}")
        elif name not in old or old[name][2] != new[name][2]:
            path, line, _ = new[name]
            print(f"::notice file={path},line={line},title=The model has rules of [{name}]"
                  f"::Look whether model/ still agrees: {files}")
            out.append(f"- `[{name}]` ({path}): {files}")
    if out:
        text = ("## Sections that the model has rules of\n\n"
                "This pull request changes them. Look whether `model/` still agrees "
                "(`model/README.md`). This check does not block the merge.\n\n"
                + "\n".join(out) + "\n")
    else:
        text = "No section that the model has rules of changes.\n"
    print(text)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
            summary.write(text)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    main(*sys.argv[1:])

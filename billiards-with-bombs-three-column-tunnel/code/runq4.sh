#!/bin/bash
# needs Lean 4.36.0 on PATH
cd "$(dirname "$0")/../lean"
for p in "$@"; do [ -f .lake/build/lib/lean/BB/Q$p/Main.olean ] && continue; s=$(date +%s); mkdir -p .lake/build/lib/lean/BB/Q$p
  n=$(ls BB/Q$p/C*.lean | wc -l); ok=1
  for i in $(seq 0 $((n-1))); do
    o=.lake/build/lib/lean/BB/Q$p/C$i.olean
    if [ -f $o.done ]; then continue; fi
    lake env lean -o $o BB/Q$p/C$i.lean > logQ${p}_c.txt 2>&1 && touch $o.done || { ok=0; echo "FAIL chunk $i" >> logQ$p.txt; cat logQ${p}_c.txt >> logQ$p.txt; break; }
    echo "chunk $i $(( $(date +%s)-s ))s" > logQ${p}_prog.txt; done
  [ $ok = 1 ] && { lake env lean -o .lake/build/lib/lean/BB/Q$p/Main.olean BB/Q$p/Main.lean >> logQ$p.txt 2>&1; echo EXIT $? $(( $(date +%s)-s ))s >> logQ$p.txt; }
done

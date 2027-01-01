for k in 2 3 4 5 6 7 8 9 10 12; do for l in 2 3 4 5 6 7 8 9 10 11 12; do
 f=$(python3 -c "from formula import formula; r=formula($k,$l); print('NA' if r is None else ' '.join(map(str,r)))")
 [ "$f" = "NA" ] && continue
 b=$(./rb $k $l | cut -d: -f2 | sed 's/^ //')
 if [ "$f" = "$b" ]; then echo "ok $k $l"; else echo "DIFF $k $l | $f | $b"; fi
done; done

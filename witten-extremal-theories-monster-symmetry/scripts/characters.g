LoadPackage("ctbllib");
t:=CharacterTable("B"); o:=OrdersClassRepresentatives(t); n:=ClassNames(t);
Print(Size(t),"\n",SizesCentralizers(t){[1..12]},"\n");
for i in [1..12] do Print(Irr(t)[i]{[1..8]},"\n"); od; Print(n{[1..12]},"\n");
m:=CharacterTable("M");; for i in [1..5] do Print(Irr(m)[i]{[1..3]},"\n"); od; Print(ClassNames(m){[1..3]},"\n");
t:=CharacterTable("2.B");; z:=ClassPositionsOfCentre(t);; Print("2.B: linear characters ",Length(LinearCharacters(t)),", smallest degrees ",Set(List(Irr(t),x->x[1])){[1..3]},"\n");

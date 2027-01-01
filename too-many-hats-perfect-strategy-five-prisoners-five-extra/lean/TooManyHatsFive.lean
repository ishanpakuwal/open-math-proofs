import Mathlib

/-!
# A perfect hat strategy for five prisoners and five extra hats

**AI-assisted proof (Claude).**

Pratt, Wagon, Wiener, Zielinski, *Too Many Hats* (Math. Intelligencer 2019, arXiv 1810.08263),
Question 2: is there a perfect strategy when `n = k = 5`?  Yes.

Five prisoners stand in a line and receive five of ten hats of distinct colours (`Fin 10`); the
other five hats are discarded.  Prisoner `i` sees the hats of the prisoners `j > i`, hears the
guesses of the prisoners `j < i`, and guesses.  They win if every guess is right.

* `Hats.any_strategy_le`: every strategy wins on at most 5040 of the 30240 hat placements.
* `Hats.perfect_strategy`: some strategy wins on exactly 5040, so with probability exactly `1/6`.
* `Hats.perfect_design`: a set of 5040 injective words of length 5 over `Fin 10` with no two at
  Hamming distance 1 (an ordered design `OD₁(4,5,10)`, i.e. a perfect independent set in the
  arrangement graph `A(10,5)`).

The set is stored as a table `F` giving the fifth colour from the first four; the kernel checks
by `decide +kernel` that every line (four positions fixed) contains exactly one member.
-/

namespace Hats

/-- The table: `F a b c d` is hex digit number `((a*10+b)*10+c)*10+d` of `T`. -/
def T : ℕ := 0x1250364003010754200070264310023605107004271005600640310750050472603001536472000000000000005602143000000000000002143580103060824060280103505014806020400358061030802540602041365800000000000002031075404001825030000000000004003718205002083710180070425031080504702307540080750421830000000000000420316070300026148048007203100000000000031007826021800076401070640830764080302062301847000000000000037106025010300568202508017030710002368000000000000256008710581700036060230850703682071500000000000001407056206058004210500420187042108007602601007580000000000075861000400472608050182750640000000000000507640310008431056014038007503640180070715006083060715004800000000000583607004043187506000000000000003257406020436800507200358040682004703035870060204608205070035476008000000000005476823000000000000006142537005026148300310758420023807164001873025600754260180064318705004258367000000000000000000000000000000000000412536004027105300630041270035100762005402067100173650040002736405002165734000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002051643000000000000000000001000430592300109240620006093516005100924000491603550032640094009325160005071043200000000003000259041000000000040000219730090307125201049050710300740597020905304504013279000210367040000000000100900436200300194270000000000601700209370020601494063090071304002790620940716300003207156000000000060023019052010005379702900063100000000005061700092305010906700956027031037906520004716002500000000000004620159502070094120900107641052900607000000000070014500964069070502601529047000356040710000000000400106509330901570040017036049500970103610409700650000000000605439000770634190500060425307000000000020059306044000392705603407900270230065090097250406504960700300000000003052764900001437256000000000005003196420705092413010420673903061205970402961075060957310402037459600000000000000000000000003016524000000000002001308450304021086050830260104052001680001684053060045830201028654300004260135000000000000000000005000914023100003964230020015962009650401400310506900053269046001492350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000245830000235149000000000000000000008400002391500010983212009800543900451008230089040545003189200603008421400106209300000000002300081904000000000012090003680104090682840001903660020348093908026140000180536220059006310000000000090030215861020089030000000000860010052913090060853508209006520360189005026108041000420956000000000081000504924008060129690120008500000000000605890041520490060824091805600300156048600439100500000000004500809031390108006401036080595008410096000000000084090650031605934080040538200650096043020000000000300042850902030964082600805903490206080565089300040000000000830425960002084316503002159460000000000014002953802609014830830590612065018209405104368090490368250000000000000000000000001020547305008203410000000000043001270803500018270740150082010047803500203875040280734150000032154700000000002000415903000000000000100973247030102059402090017530407500915090034702105027943003002184054000390521000000000000000000001900084032020090518351000208498000139054350040290824008513900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014008037270000241390200031894000000000000000000003720008901809001042719300070482480079003431009278005807020311050007392300010852900000000002300009187000000000009102007585790801003723090080581203059700020470158209015070414002900850000000000728000094181007005920000000000451008007909508204075740910820071003508400304190575100904038000000000080400710931980300075745089000100000000004300758009359018704002508047033040972005830005940200000000004720030809509020730825007809040480395007000000000079304285000430157820502073194049003821500000000000319002847025108097301280470590735091408087402953000000000000000000000000610740320102068403001008732400000000000203006178062001084707840300610438002706034702168000470023610000000000300402109640200301790000000000109000763200610907246019074003200306940770320169400004036182200001936400000000000900028431000000000083010029061402060098360800104942090806036103094820023007104830100924078300004129000000000000000000002180000793470002098170900180340940037802142008937000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310008627600200197326090008311730009082000000000000000000007298000106016300709880270063093981002760010802047670290006414001080962249001070800000000000617000829000000000019400600876782090004826407019004610870031047030096090301608483000910470000000000703800906161840000790000000000369007400847190680300723060804003402670964000923087280004903000000000039620080078049070602430708900600000000002698037400068201473040930671201208039640314007289000000000006729001380291708046084310960707364028900000000000000000000000020607351000830612501007085320281000673000000000005128007060653001087036720500807351028600015006723000000000050001096327050302901306200109700000000001007200569003190705660297003052093605170060310205830012059060000000000530000182920080093610000000000020960018561058000938900306502150290863003208051072090701035120090035800000000000130008729000000000070501008928500309071578000290339102075800702001836103900076269010020833020007198000000000000000000002680000971731800600902930086078167009320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002507006810065900127810200059619802000756719000802000000000000000000005097100068250860070976218009500187300065500310607935096080010710905083169000703800000000008961000057000000000070358090066358701090003860750270520096030603205809259080030783070029060000000000672590000839607080050000000000528930670005612083706017302590230580196082301097507923006180000000000051987006201789605030365290780000000000000000000000000276014502016800540720850401014007086200172005860000000000046510007805840206070658410720005147060200000000001009060425001029075460240001792005700961000000000050906100477042950006406712059004008205616004150092000000000042009001850602010948510800062900000000001509480006200569080489012604500580100724405002097150004108920000000000291008040717209000580000000000014079008584002705097290850140021406008700970104262408090601710002084900000000008960000172000000000060810700944629000708174208096001620008755021600709090520016880901005271287000096000000000000000000007608900051675080090225197006800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004871005670159000648600150049145007009847090600816591800007000000000000000000000967480005518469007006072504082060490507450280090659407800027098020604028960070500000000008754060009000000000064259708000725680140104927065061049205802580410970846109072076521008900000000000491785006052987604000000000000000000000000374510060403105068035001408706080370410160708035008167005400000000000745860003051438607000601370540000000000000539604110004790357093014006605190007350140600970000000000403760500930497510600501480036100306405900000000008100395004640900108330051060984900850061000000000006049380055308619040040035807150401070934900031085000000000017800900347310805009059071004800000000003050489007813097405000370140683060079041810406003949100080730000000000069300108717490800060000000000730809600464810370900758601003001930506713008090563580700091803100607900000000006107900085000000000059630070087695108030061580004740016900756508910004704018005901640700985789000061000000000000000000008490750006195746008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000384076005609573000450096840030430957008394006800785073090067658400009000000000000000000004763895000014376508070549160303601458090579083104043170890601938607050846519007000000000006589374000000000000000000000000054320607060503480205304027080027086304078260500302087604050340857006000000000004632785000032754006000000000040036025093090025407204906070300672093056050470902700539600400000000005024937600020860530400029364050000000000240085900343000286096509300802800429050659030640080000000000360548290000402378057000459302050032890400000000003290074008893000250754208007094750980003000000000023807954000480072603602300790430020894068740090302000000000023080067094967020008069403800700000000007239064800062530070830907025065208906003730020890509630078020000000000258900060780376050090000000000675280930007640805025047260009290045060802509708048602090407702580090600000000006489700005000000000045986207000503468007406907500363048900055080734009743800900636509070080795680004000000000000000000008947356000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003578264002035694700840926530049203875006784032900529370860076429508003568479000000000000000000000000000000000004513276003042516800480325170071206843006218073500167480520053871604002536748000000000000002361547000000000006002934150204075139040310729605019306720709512064010574690303064297500000000000001053648205009421630000000000035001829408204036190190320856026089104504301695080640285930000000000000710482350103097452021008954300000000000732001984032507019808940250170548013709045903287000000000000036802714020140963704603018920129003478000000000007182009630642107089037490810608937062400000000000002371065807063209150850160239051209078303698001720000000000017528009606915308070238970560000000000000481250760605271049052091608404710890520194702068025986001700000000000816497005076254809000000000000065487103030916570401405389060793041805061830940708367105090451976008000000000005748936000000000000005427386004027365900390842650083502794002469087300673590280052846907007693854000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def F (a b c d : ℕ) : ℕ := (T >>> (4 * (((a * 10 + b) * 10 + c) * 10 + d))) % 16

def d5 (a b c d e : ℕ) : Bool :=
  a != b && a != c && a != d && a != e && b != c && b != d && b != e && c != d && c != e && d != e

def d4 (a b c d : ℕ) : Bool := a != b && a != c && a != d && b != c && b != d && c != d

/-- Membership in the design, on natural numbers. -/
def mem (a b c d e : ℕ) : Bool := d5 a b c d e && F a b c d == e

def cnt (f : ℕ → Bool) : ℕ := ((List.range 10).filter f).length

def chk (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range 10).all fun a => (List.range 10).all fun b => (List.range 10).all fun c =>
    (List.range 10).all fun d => !d4 a b c d || cnt (fun x => f x a b c d) == 1

theorem chk0 : chk (fun x a b c d => mem x a b c d) = true := by decide +kernel
theorem chk1 : chk (fun x a b c d => mem a x b c d) = true := by decide +kernel
theorem chk2 : chk (fun x a b c d => mem a b x c d) = true := by decide +kernel
theorem chk3 : chk (fun x a b c d => mem a b c x d) = true := by decide +kernel
theorem chk4 : chk (fun x a b c d => mem a b c d x) = true := by decide +kernel

theorem chk_spec {f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (h : chk f = true) {a b c d : ℕ}
    (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10) (h4 : d4 a b c d = true) :
    ∃ z, (List.range 10).filter (fun x => f x a b c d) = [z] := by
  simp only [chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h a ha b hb c hc d hd with h' | h'
  · simp [h4] at h'
  · exact List.length_eq_one_iff.1 h'

theorem filter_eq {f : ℕ → Bool} {z x y : ℕ} (hz : (List.range 10).filter f = [z])
    (hx : x < 10) (hy : y < 10) (fx : f x = true) (fy : f y = true) : x = y := by
  have h1 : x ∈ (List.range 10).filter f := List.mem_filter.2 ⟨List.mem_range.2 hx, fx⟩
  have h2 : y ∈ (List.range 10).filter f := List.mem_filter.2 ⟨List.mem_range.2 hy, fy⟩
  rw [hz, List.mem_singleton] at h1 h2
  rw [h1, h2]

/-- Membership for a word `Fin 5 → Fin 10`. -/
def memF (v : Fin 5 → Fin 10) : Bool := mem (v 0) (v 1) (v 2) (v 3) (v 4)

theorem memF_d5 {v : Fin 5 → Fin 10} (h : memF v = true) :
    (v 0 : ℕ) ≠ v 1 ∧ (v 0 : ℕ) ≠ v 2 ∧ (v 0 : ℕ) ≠ v 3 ∧ (v 0 : ℕ) ≠ v 4 ∧ (v 1 : ℕ) ≠ v 2 ∧
    (v 1 : ℕ) ≠ v 3 ∧ (v 1 : ℕ) ≠ v 4 ∧ (v 2 : ℕ) ≠ v 3 ∧ (v 2 : ℕ) ≠ v 4 ∧ (v 3 : ℕ) ≠ v 4 := by
  simp only [memF, mem, d5, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  tauto

theorem memF_inj {v : Fin 5 → Fin 10} (h : memF v = true) : Function.Injective v := by
  have := memF_d5 h
  intro i j hij
  have hij' : (v i : ℕ) = v j := congrArg Fin.val hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Each line contains at most one member of the design. -/
theorem line_unique (i : Fin 5) {v : Fin 5 → Fin 10} (hv : memF v = true) {x : Fin 10}
    (hx : memF (Function.update v i x) = true) : x = v i := by
  have hd := memF_d5 hv
  apply Fin.ext
  fin_cases i
  · obtain ⟨z, hz⟩ := chk_spec chk0 (v 1).isLt (v 2).isLt (v 3).isLt (v 4).isLt
      (by simp only [d4, Bool.and_eq_true, bne_iff_ne, ne_eq]; tauto)
    exact filter_eq hz x.isLt (v 0).isLt (by simpa [memF, Function.update] using hx)
      (by simpa [memF] using hv)
  · obtain ⟨z, hz⟩ := chk_spec chk1 (v 0).isLt (v 2).isLt (v 3).isLt (v 4).isLt
      (by simp only [d4, Bool.and_eq_true, bne_iff_ne, ne_eq]; tauto)
    exact filter_eq hz x.isLt (v 1).isLt (by simpa [memF, Function.update] using hx)
      (by simpa [memF] using hv)
  · obtain ⟨z, hz⟩ := chk_spec chk2 (v 0).isLt (v 1).isLt (v 3).isLt (v 4).isLt
      (by simp only [d4, Bool.and_eq_true, bne_iff_ne, ne_eq]; tauto)
    exact filter_eq hz x.isLt (v 2).isLt (by simpa [memF, Function.update] using hx)
      (by simpa [memF] using hv)
  · obtain ⟨z, hz⟩ := chk_spec chk3 (v 0).isLt (v 1).isLt (v 2).isLt (v 4).isLt
      (by simp only [d4, Bool.and_eq_true, bne_iff_ne, ne_eq]; tauto)
    exact filter_eq hz x.isLt (v 3).isLt (by simpa [memF, Function.update] using hx)
      (by simpa [memF] using hv)
  · obtain ⟨z, hz⟩ := chk_spec chk4 (v 0).isLt (v 1).isLt (v 2).isLt (v 3).isLt
      (by simp only [d4, Bool.and_eq_true, bne_iff_ne, ne_eq]; tauto)
    exact filter_eq hz x.isLt (v 4).isLt (by simpa [memF, Function.update] using hx)
      (by simpa [memF] using hv)

/-! ## The game -/

/-- A strategy: prisoner `i` guesses from a view of the line in which their own entry is hidden. -/
abbrev Strategy := Fin 5 → (Fin 5 → Fin 10) → Fin 10

/-- What prisoner `i` knows: the guesses `g j` for `j < i` and the hats `h j` for `j > i`. -/
def view (h g : Fin 5 → Fin 10) (i : Fin 5) : Fin 5 → Fin 10 :=
  fun j => if j < i then g j else if i < j then h j else 0

def step (s : Strategy) (h : Fin 5 → Fin 10) (i : Fin 5) (g : Fin 5 → Fin 10) : Fin 5 → Fin 10 :=
  Function.update g i (s i (view h g i))

/-- The guesses, made in the order 0, 1, 2, 3, 4. -/
def play (s : Strategy) (h : Fin 5 → Fin 10) : Fin 5 → Fin 10 :=
  step s h 4 (step s h 3 (step s h 2 (step s h 1 (step s h 0 (fun _ => 0)))))

/-- Hat placements on which strategy `s` wins. -/
noncomputable def wins (s : Strategy) : Finset (Fin 5 ↪ Fin 10) :=
  Finset.univ.filter fun h => play s h = h

theorem card_placements : Fintype.card (Fin 5 ↪ Fin 10) = 30240 := by
  simp [Fintype.card_embedding_eq]

theorem card_four : Fintype.card (Fin 4 ↪ Fin 10) = 5040 := by
  simp [Fintype.card_embedding_eq]

theorem play_zero (s : Strategy) (h : Fin 5 → Fin 10) :
    play s h 0 = s 0 (view h (fun _ => 0) 0) := by
  simp [play, step]

/-- No strategy wins on more than 5040 placements: the first guess depends only on the
other four hats. -/
theorem any_strategy_le (s : Strategy) : (wins s).card ≤ 5040 := by
  rw [← card_four, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun h => (Fin.succEmb 4).trans h)
    (fun _ _ => Finset.mem_univ _) ?_
  intro h hh h' hh' he
  simp only [wins, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hh hh'
  have ht : ∀ k : Fin 4, h k.succ = h' k.succ := fun k =>
    DFunLike.congr_fun he k
  have hv : view h (fun _ => 0) 0 = view h' (fun _ => 0) 0 := by
    funext j
    simp only [view]
    by_cases hj : j = 0
    · simp [hj]
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
      simp [ht k]
  have h0 : h 0 = h' 0 := by
    rw [← congrFun hh 0, ← congrFun hh' 0, play_zero, play_zero, hv]
  apply DFunLike.ext
  intro j
  by_cases hj : j = 0
  · rw [hj]; exact h0
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact ht k

/-! ## The perfect strategy -/

/-- Prisoner `i` names the first colour that completes their view to a member of the design. -/
def sPer : Strategy := fun i w =>
  ((List.finRange 10).find? fun x => memF (Function.update w i x)).getD 0

theorem sPer_eq {i : Fin 5} {v w : Fin 5 → Fin 10} (hv : memF v = true)
    (hw : ∀ k, k ≠ i → w k = v k) : sPer i w = v i := by
  have hu : ∀ x, Function.update w i x = Function.update v i x := by
    intro x; funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk, hw k hk]
  simp only [sPer, hu]
  cases hf : (List.finRange 10).find? (fun x => memF (Function.update v i x)) with
  | none =>
    have := List.find?_eq_none.1 hf (v i) (List.mem_finRange _)
    simp [hv] at this
  | some y =>
    have hy := List.find?_some hf
    simpa using line_unique i hv hy

theorem stage {h : Fin 5 → Fin 10} (hh : memF h = true) (i : Fin 5) (g : Fin 5 → Fin 10)
    (hg : ∀ j : Fin 5, j.val < i.val → g j = h j) :
    ∀ j : Fin 5, j.val ≤ i.val → step sPer h i g j = h j := by
  intro j hj
  by_cases hji : j = i
  · subst hji
    simp only [step, Function.update_self]
    apply sPer_eq hh
    intro k hk
    simp only [view]
    rcases lt_trichotomy k j with h1 | h1 | h1
    · simp [h1, hg k h1]
    · exact absurd h1 hk
    · simp [h1, not_lt.2 h1.le]
  · simp only [step, Function.update_of_ne hji]
    exact hg j (lt_of_le_of_ne hj (fun e => hji (Fin.ext e)))

theorem play_of_mem {h : Fin 5 → Fin 10} (hh : memF h = true) : play sPer h = h := by
  have s0 := stage hh 0 (fun _ => 0) (by intro j hj; simp at hj)
  have s1 := stage hh 1 _ (fun j hj => s0 j (by simp at hj ⊢; omega))
  have s2 := stage hh 2 _ (fun j hj => s1 j (by simp at hj ⊢; omega))
  have s3 := stage hh 3 _ (fun j hj => s2 j (by simp at hj ⊢; omega))
  have s4 := stage hh 4 _ (fun j hj => s3 j (by simp at hj ⊢; omega))
  funext j
  exact s4 j (by simp; omega)

/-- The design as a set of hat placements. -/
noncomputable def X : Finset (Fin 5 ↪ Fin 10) := Finset.univ.filter fun h => memF h = true

theorem X_sub_wins : X ⊆ wins sPer := by
  intro h hh
  simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hh
  simp [wins, play_of_mem hh]

/-- Completing four distinct colours to a member of the design. -/
def ext (e : Fin 4 ↪ Fin 10) : Fin 5 → Fin 10 :=
  Function.update ![e 0, e 1, e 2, e 3, 0] 4 (sPer 4 ![e 0, e 1, e 2, e 3, 0])

theorem ext_mem (e : Fin 4 ↪ Fin 10) : memF (ext e) = true := by
  have hne : ∀ i j : Fin 4, i ≠ j → (e i : ℕ) ≠ e j := fun i j hij h =>
    hij (e.injective (Fin.ext h))
  obtain ⟨z, hz⟩ := chk_spec chk4 (e 0).isLt (e 1).isLt (e 2).isLt (e 3).isLt
    (by simp only [d4, Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨⟨⟨⟨⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩, hne 0 3 (by decide)⟩,
          hne 1 2 (by decide)⟩, hne 1 3 (by decide)⟩, hne 2 3 (by decide)⟩)
  have hzm : z ∈ (List.range 10).filter (fun x => mem (e 0) (e 1) (e 2) (e 3) x) := by
    rw [hz]; exact List.mem_singleton_self z
  rw [List.mem_filter, List.mem_range] at hzm
  unfold ext sPer
  cases hf : (List.finRange 10).find?
      (fun x => memF (Function.update ![e 0, e 1, e 2, e 3, 0] 4 x)) with
  | none =>
    have := List.find?_eq_none.1 hf ⟨z, hzm.1⟩ (List.mem_finRange _)
    simp [memF, Function.update] at this
    exact absurd hzm.2 (by simpa using this)
  | some y => simpa using List.find?_some hf

def extE (e : Fin 4 ↪ Fin 10) : Fin 5 ↪ Fin 10 := ⟨ext e, memF_inj (ext_mem e)⟩

theorem card_X : X.card = 5040 := by
  apply le_antisymm
  · exact (Finset.card_le_card X_sub_wins).trans (any_strategy_le sPer)
  · rw [← card_four, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn extE (fun e _ => ?_) ?_
    · simp [X, extE, ext_mem]
    · intro e _ e' _ he
      have := fun j => DFunLike.congr_fun he j
      apply DFunLike.ext
      intro k
      fin_cases k
      · simpa [extE, ext, Function.update] using this 0
      · simpa [extE, ext, Function.update] using this 1
      · simpa [extE, ext, Function.update] using this 2
      · simpa [extE, ext, Function.update] using this 3

/-- **Perfect strategy.** `sPer` wins on exactly 5040 of the 30240 placements: probability `1/6`,
the largest possible (`any_strategy_le`). -/
theorem perfect_strategy :
    (wins sPer).card = 5040 ∧
    ((wins sPer).card : ℚ) / Fintype.card (Fin 5 ↪ Fin 10) = 1 / 6 := by
  have h : (wins sPer).card = 5040 :=
    le_antisymm (any_strategy_le sPer) (card_X ▸ Finset.card_le_card X_sub_wins)
  refine ⟨h, ?_⟩
  rw [h, card_placements]; norm_num

/-- Hamming distance of two words. -/
def hdist (x y : Fin 5 → Fin 10) : ℕ := (Finset.univ.filter fun i => x i ≠ y i).card

/-- **The design.** 5040 injective words of length 5 over 10 symbols, no two at Hamming
distance 1: an `OD₁(4,5,10)`, i.e. a perfect independent set of the arrangement graph `A(10,5)`. -/
theorem perfect_design :
    X.card = 5040 ∧ ∀ x ∈ X, ∀ y ∈ X, hdist x y ≠ 1 := by
  refine ⟨card_X, ?_⟩
  intro x hx y hy h1
  simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
  have hne : x i ≠ y i := by
    have : i ∈ Finset.univ.filter fun j => x j ≠ y j := by rw [hi]; simp
    simpa using this
  have heq : ∀ j, j ≠ i → x j = y j := by
    intro j hj
    by_contra hc
    have : j ∈ Finset.univ.filter fun j => x j ≠ y j := by simpa using hc
    rw [hi, Finset.mem_singleton] at this
    exact hj this
  have hyu : (⇑y : Fin 5 → Fin 10) = Function.update x i (y i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, heq j hj]
  rw [hyu] at hy
  exact hne (line_unique i hx hy).symm

end Hats

#print axioms Hats.perfect_strategy
#print axioms Hats.perfect_design
#print axioms Hats.any_strategy_le

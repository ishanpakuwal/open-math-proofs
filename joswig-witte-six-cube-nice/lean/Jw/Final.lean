import Jw.Ok0
import Jw.Ok1
import Jw.Ok2
import Jw.Ok3
import Jw.Ok4
import Jw.Ok5
import Jw.Ok6
import Jw.Ok7
import Jw.Ok8

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace JW6

/-- The seven polynomials F_{C6,j,s} of Joswig–Witte, Problem prob:C6, copied from the arXiv source. -/
def F0 (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  1 + s ^ 2 * x5 * x6 + s ^ 8 * x1 * x6 + s ^ 55 * x1 * x3 + s ^ 57 * x1 * x3 * x5 * x6 + s ^ 124 * x2 * x3 + s ^ 151 * x2 * x3 * x5 * x6 + s ^ 157 * x1 * x2 * x3 * x6 + s ^ 197 * x1 * x2 * x4 + s ^ 218 * x2 * x4 * x6 + s ^ 224 * x1 * x2 * x4 * x5 * x6
def F1 (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x6 + s ^ 4 * x1 * x5 + s ^ 41 * x2 * x5 * x6 + s ^ 55 * x1 * x3 * x6 + s ^ 122 * x1 * x4 * x5 * x6 + s ^ 128 * x1 * x2 * x3 * x5 + s ^ 149 * x2 * x3 * x6 + s ^ 167 * x3 * x4 * x5 * x6 + s ^ 189 * x2 * x4 * x5 + s ^ 222 * x1 * x2 * x4 * x6
def F2 (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x5 + s ^ 8 * x1 * x5 * x6 + s ^ 55 * x1 * x3 * x5 + s ^ 124 * x2 * x3 * x5 + s ^ 157 * x1 * x2 * x3 * x5 * x6 + s ^ 197 * x1 * x2 * x4 * x5 + s ^ 218 * x2 * x4 * x5 * x6
def F3 (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1 + s ^ 8 * x2 * x5 + s ^ 35 * x3 * x6 + s ^ 55 * x4 * x5 * x6 + s ^ 89 * x1 * x4 * x5 + s ^ 92 * x1 * x2 * x6 + s ^ 124 * x1 * x2 * x3 + s ^ 134 * x3 * x4 * x5 + s ^ 185 * x2 * x4 + s ^ 218 * x1 * x3 * x4 * x6 + s ^ 311 * x2 * x3 * x4 * x6 + s ^ 380 * x1 * x2 * x3 * x4 * x5 * x6
def F4 (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x2 + s ^ 10 * x3 * x5 + s ^ 39 * x4 * x6 + s ^ 67 * x1 * x2 * x5 + s ^ 81 * x1 * x4 + s ^ 126 * x3 * x4 + s ^ 193 * x1 * x3 * x4 * x5 + s ^ 286 * x2 * x3 * x4 * x5 + s ^ 364 * x1 * x2 * x3 * x4 * x6
def F5 (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x3 + s ^ 12 * x4 * x5 + s ^ 37 * x2 * x6 + s ^ 57 * x1 * x2 + s ^ 118 * x1 * x4 * x6 + s ^ 163 * x3 * x4 * x6 + s ^ 183 * x1 * x3 * x4 + s ^ 276 * x2 * x3 * x4 + s ^ 337 * x1 * x2 * x3 * x4 * x5
def F6 (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x4 + s ^ 49 * x3 * x5 * x6 + s ^ 106 * x1 * x2 * x5 * x6 + s ^ 325 * x1 * x2 * x3 * x4 + s ^ 325 * x2 * x3 * x4 * x5 * x6 + s ^ 232 * x1 * x3 * x4 * x5 * x6
def QH (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  1 + s ^ 8 * x1 * x6 + s ^ 55 * x1 * x3 + s ^ 124 * x2 * x3 + s ^ 157 * x1 * x2 * x3 * x6 + s ^ 197 * x1 * x2 * x4 + s ^ 218 * x2 * x4 * x6
def QA (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  1 + s ^ 55 * x1 * x3 + s ^ 149 * x2 * x3 + s ^ 222 * x1 * x2 * x4
def QG (s x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  s ^ 4 * x1 + s ^ 41 * x2 * x6 + s ^ 122 * x1 * x4 * x6 + s ^ 128 * x1 * x2 * x3 + s ^ 167 * x3 * x4 * x6 + s ^ 189 * x2 * x4

lemma iF2 (s x1 x2 x3 x4 x5 x6 : ℝ) : F2 s x1 x2 x3 x4 x5 x6 = x5 * QH s x1 x2 x3 x4 x5 x6 := by
  unfold F2 QH; ring
lemma iF0 (s x1 x2 x3 x4 x5 x6 : ℝ) : F0 s x1 x2 x3 x4 x5 x6 =
    QH s x1 x2 x3 x4 x5 x6 + s ^ 2 * x5 * x6 * QA s x1 x2 x3 x4 x5 x6 := by
  unfold F0 QH QA; ring
lemma iF1 (s x1 x2 x3 x4 x5 x6 : ℝ) : F1 s x1 x2 x3 x4 x5 x6 =
    x6 * QA s x1 x2 x3 x4 x5 x6 + x5 * QG s x1 x2 x3 x4 x5 x6 := by
  unfold F1 QA QG; ring

/-- all 729 sign patterns are refuted by the certificate trees (kernel computation) -/
theorem all_ok : ∀ a b c d e f : Fin 3,
    check NN 100 [a.val, b.val, c.val, d.val, e.val, f.val] [] []
      (treeFor a.val b.val c.val d.val e.val f.val) = true := by
  intro a b c d e f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f
  · exact ok0
  · exact ok243
  · exact ok486
  · exact ok81
  · exact ok324
  · exact ok567
  · exact ok162
  · exact ok405
  · exact ok648
  · exact ok27
  · exact ok270
  · exact ok513
  · exact ok108
  · exact ok351
  · exact ok594
  · exact ok189
  · exact ok432
  · exact ok675
  · exact ok54
  · exact ok297
  · exact ok540
  · exact ok135
  · exact ok378
  · exact ok621
  · exact ok216
  · exact ok459
  · exact ok702
  · exact ok9
  · exact ok252
  · exact ok495
  · exact ok90
  · exact ok333
  · exact ok576
  · exact ok171
  · exact ok414
  · exact ok657
  · exact ok36
  · exact ok279
  · exact ok522
  · exact ok117
  · exact ok360
  · exact ok603
  · exact ok198
  · exact ok441
  · exact ok684
  · exact ok63
  · exact ok306
  · exact ok549
  · exact ok144
  · exact ok387
  · exact ok630
  · exact ok225
  · exact ok468
  · exact ok711
  · exact ok18
  · exact ok261
  · exact ok504
  · exact ok99
  · exact ok342
  · exact ok585
  · exact ok180
  · exact ok423
  · exact ok666
  · exact ok45
  · exact ok288
  · exact ok531
  · exact ok126
  · exact ok369
  · exact ok612
  · exact ok207
  · exact ok450
  · exact ok693
  · exact ok72
  · exact ok315
  · exact ok558
  · exact ok153
  · exact ok396
  · exact ok639
  · exact ok234
  · exact ok477
  · exact ok720
  · exact ok3
  · exact ok246
  · exact ok489
  · exact ok84
  · exact ok327
  · exact ok570
  · exact ok165
  · exact ok408
  · exact ok651
  · exact ok30
  · exact ok273
  · exact ok516
  · exact ok111
  · exact ok354
  · exact ok597
  · exact ok192
  · exact ok435
  · exact ok678
  · exact ok57
  · exact ok300
  · exact ok543
  · exact ok138
  · exact ok381
  · exact ok624
  · exact ok219
  · exact ok462
  · exact ok705
  · exact ok12
  · exact ok255
  · exact ok498
  · exact ok93
  · exact ok336
  · exact ok579
  · exact ok174
  · exact ok417
  · exact ok660
  · exact ok39
  · exact ok282
  · exact ok525
  · exact ok120
  · exact ok363
  · exact ok606
  · exact ok201
  · exact ok444
  · exact ok687
  · exact ok66
  · exact ok309
  · exact ok552
  · exact ok147
  · exact ok390
  · exact ok633
  · exact ok228
  · exact ok471
  · exact ok714
  · exact ok21
  · exact ok264
  · exact ok507
  · exact ok102
  · exact ok345
  · exact ok588
  · exact ok183
  · exact ok426
  · exact ok669
  · exact ok48
  · exact ok291
  · exact ok534
  · exact ok129
  · exact ok372
  · exact ok615
  · exact ok210
  · exact ok453
  · exact ok696
  · exact ok75
  · exact ok318
  · exact ok561
  · exact ok156
  · exact ok399
  · exact ok642
  · exact ok237
  · exact ok480
  · exact ok723
  · exact ok6
  · exact ok249
  · exact ok492
  · exact ok87
  · exact ok330
  · exact ok573
  · exact ok168
  · exact ok411
  · exact ok654
  · exact ok33
  · exact ok276
  · exact ok519
  · exact ok114
  · exact ok357
  · exact ok600
  · exact ok195
  · exact ok438
  · exact ok681
  · exact ok60
  · exact ok303
  · exact ok546
  · exact ok141
  · exact ok384
  · exact ok627
  · exact ok222
  · exact ok465
  · exact ok708
  · exact ok15
  · exact ok258
  · exact ok501
  · exact ok96
  · exact ok339
  · exact ok582
  · exact ok177
  · exact ok420
  · exact ok663
  · exact ok42
  · exact ok285
  · exact ok528
  · exact ok123
  · exact ok366
  · exact ok609
  · exact ok204
  · exact ok447
  · exact ok690
  · exact ok69
  · exact ok312
  · exact ok555
  · exact ok150
  · exact ok393
  · exact ok636
  · exact ok231
  · exact ok474
  · exact ok717
  · exact ok24
  · exact ok267
  · exact ok510
  · exact ok105
  · exact ok348
  · exact ok591
  · exact ok186
  · exact ok429
  · exact ok672
  · exact ok51
  · exact ok294
  · exact ok537
  · exact ok132
  · exact ok375
  · exact ok618
  · exact ok213
  · exact ok456
  · exact ok699
  · exact ok78
  · exact ok321
  · exact ok564
  · exact ok159
  · exact ok402
  · exact ok645
  · exact ok240
  · exact ok483
  · exact ok726
  · exact ok1
  · exact ok244
  · exact ok487
  · exact ok82
  · exact ok325
  · exact ok568
  · exact ok163
  · exact ok406
  · exact ok649
  · exact ok28
  · exact ok271
  · exact ok514
  · exact ok109
  · exact ok352
  · exact ok595
  · exact ok190
  · exact ok433
  · exact ok676
  · exact ok55
  · exact ok298
  · exact ok541
  · exact ok136
  · exact ok379
  · exact ok622
  · exact ok217
  · exact ok460
  · exact ok703
  · exact ok10
  · exact ok253
  · exact ok496
  · exact ok91
  · exact ok334
  · exact ok577
  · exact ok172
  · exact ok415
  · exact ok658
  · exact ok37
  · exact ok280
  · exact ok523
  · exact ok118
  · exact ok361
  · exact ok604
  · exact ok199
  · exact ok442
  · exact ok685
  · exact ok64
  · exact ok307
  · exact ok550
  · exact ok145
  · exact ok388
  · exact ok631
  · exact ok226
  · exact ok469
  · exact ok712
  · exact ok19
  · exact ok262
  · exact ok505
  · exact ok100
  · exact ok343
  · exact ok586
  · exact ok181
  · exact ok424
  · exact ok667
  · exact ok46
  · exact ok289
  · exact ok532
  · exact ok127
  · exact ok370
  · exact ok613
  · exact ok208
  · exact ok451
  · exact ok694
  · exact ok73
  · exact ok316
  · exact ok559
  · exact ok154
  · exact ok397
  · exact ok640
  · exact ok235
  · exact ok478
  · exact ok721
  · exact ok4
  · exact ok247
  · exact ok490
  · exact ok85
  · exact ok328
  · exact ok571
  · exact ok166
  · exact ok409
  · exact ok652
  · exact ok31
  · exact ok274
  · exact ok517
  · exact ok112
  · exact ok355
  · exact ok598
  · exact ok193
  · exact ok436
  · exact ok679
  · exact ok58
  · exact ok301
  · exact ok544
  · exact ok139
  · exact ok382
  · exact ok625
  · exact ok220
  · exact ok463
  · exact ok706
  · exact ok13
  · exact ok256
  · exact ok499
  · exact ok94
  · exact ok337
  · exact ok580
  · exact ok175
  · exact ok418
  · exact ok661
  · exact ok40
  · exact ok283
  · exact ok526
  · exact ok121
  · exact ok364
  · exact ok607
  · exact ok202
  · exact ok445
  · exact ok688
  · exact ok67
  · exact ok310
  · exact ok553
  · exact ok148
  · exact ok391
  · exact ok634
  · exact ok229
  · exact ok472
  · exact ok715
  · exact ok22
  · exact ok265
  · exact ok508
  · exact ok103
  · exact ok346
  · exact ok589
  · exact ok184
  · exact ok427
  · exact ok670
  · exact ok49
  · exact ok292
  · exact ok535
  · exact ok130
  · exact ok373
  · exact ok616
  · exact ok211
  · exact ok454
  · exact ok697
  · exact ok76
  · exact ok319
  · exact ok562
  · exact ok157
  · exact ok400
  · exact ok643
  · exact ok238
  · exact ok481
  · exact ok724
  · exact ok7
  · exact ok250
  · exact ok493
  · exact ok88
  · exact ok331
  · exact ok574
  · exact ok169
  · exact ok412
  · exact ok655
  · exact ok34
  · exact ok277
  · exact ok520
  · exact ok115
  · exact ok358
  · exact ok601
  · exact ok196
  · exact ok439
  · exact ok682
  · exact ok61
  · exact ok304
  · exact ok547
  · exact ok142
  · exact ok385
  · exact ok628
  · exact ok223
  · exact ok466
  · exact ok709
  · exact ok16
  · exact ok259
  · exact ok502
  · exact ok97
  · exact ok340
  · exact ok583
  · exact ok178
  · exact ok421
  · exact ok664
  · exact ok43
  · exact ok286
  · exact ok529
  · exact ok124
  · exact ok367
  · exact ok610
  · exact ok205
  · exact ok448
  · exact ok691
  · exact ok70
  · exact ok313
  · exact ok556
  · exact ok151
  · exact ok394
  · exact ok637
  · exact ok232
  · exact ok475
  · exact ok718
  · exact ok25
  · exact ok268
  · exact ok511
  · exact ok106
  · exact ok349
  · exact ok592
  · exact ok187
  · exact ok430
  · exact ok673
  · exact ok52
  · exact ok295
  · exact ok538
  · exact ok133
  · exact ok376
  · exact ok619
  · exact ok214
  · exact ok457
  · exact ok700
  · exact ok79
  · exact ok322
  · exact ok565
  · exact ok160
  · exact ok403
  · exact ok646
  · exact ok241
  · exact ok484
  · exact ok727
  · exact ok2
  · exact ok245
  · exact ok488
  · exact ok83
  · exact ok326
  · exact ok569
  · exact ok164
  · exact ok407
  · exact ok650
  · exact ok29
  · exact ok272
  · exact ok515
  · exact ok110
  · exact ok353
  · exact ok596
  · exact ok191
  · exact ok434
  · exact ok677
  · exact ok56
  · exact ok299
  · exact ok542
  · exact ok137
  · exact ok380
  · exact ok623
  · exact ok218
  · exact ok461
  · exact ok704
  · exact ok11
  · exact ok254
  · exact ok497
  · exact ok92
  · exact ok335
  · exact ok578
  · exact ok173
  · exact ok416
  · exact ok659
  · exact ok38
  · exact ok281
  · exact ok524
  · exact ok119
  · exact ok362
  · exact ok605
  · exact ok200
  · exact ok443
  · exact ok686
  · exact ok65
  · exact ok308
  · exact ok551
  · exact ok146
  · exact ok389
  · exact ok632
  · exact ok227
  · exact ok470
  · exact ok713
  · exact ok20
  · exact ok263
  · exact ok506
  · exact ok101
  · exact ok344
  · exact ok587
  · exact ok182
  · exact ok425
  · exact ok668
  · exact ok47
  · exact ok290
  · exact ok533
  · exact ok128
  · exact ok371
  · exact ok614
  · exact ok209
  · exact ok452
  · exact ok695
  · exact ok74
  · exact ok317
  · exact ok560
  · exact ok155
  · exact ok398
  · exact ok641
  · exact ok236
  · exact ok479
  · exact ok722
  · exact ok5
  · exact ok248
  · exact ok491
  · exact ok86
  · exact ok329
  · exact ok572
  · exact ok167
  · exact ok410
  · exact ok653
  · exact ok32
  · exact ok275
  · exact ok518
  · exact ok113
  · exact ok356
  · exact ok599
  · exact ok194
  · exact ok437
  · exact ok680
  · exact ok59
  · exact ok302
  · exact ok545
  · exact ok140
  · exact ok383
  · exact ok626
  · exact ok221
  · exact ok464
  · exact ok707
  · exact ok14
  · exact ok257
  · exact ok500
  · exact ok95
  · exact ok338
  · exact ok581
  · exact ok176
  · exact ok419
  · exact ok662
  · exact ok41
  · exact ok284
  · exact ok527
  · exact ok122
  · exact ok365
  · exact ok608
  · exact ok203
  · exact ok446
  · exact ok689
  · exact ok68
  · exact ok311
  · exact ok554
  · exact ok149
  · exact ok392
  · exact ok635
  · exact ok230
  · exact ok473
  · exact ok716
  · exact ok23
  · exact ok266
  · exact ok509
  · exact ok104
  · exact ok347
  · exact ok590
  · exact ok185
  · exact ok428
  · exact ok671
  · exact ok50
  · exact ok293
  · exact ok536
  · exact ok131
  · exact ok374
  · exact ok617
  · exact ok212
  · exact ok455
  · exact ok698
  · exact ok77
  · exact ok320
  · exact ok563
  · exact ok158
  · exact ok401
  · exact ok644
  · exact ok239
  · exact ok482
  · exact ok725
  · exact ok8
  · exact ok251
  · exact ok494
  · exact ok89
  · exact ok332
  · exact ok575
  · exact ok170
  · exact ok413
  · exact ok656
  · exact ok35
  · exact ok278
  · exact ok521
  · exact ok116
  · exact ok359
  · exact ok602
  · exact ok197
  · exact ok440
  · exact ok683
  · exact ok62
  · exact ok305
  · exact ok548
  · exact ok143
  · exact ok386
  · exact ok629
  · exact ok224
  · exact ok467
  · exact ok710
  · exact ok17
  · exact ok260
  · exact ok503
  · exact ok98
  · exact ok341
  · exact ok584
  · exact ok179
  · exact ok422
  · exact ok665
  · exact ok44
  · exact ok287
  · exact ok530
  · exact ok125
  · exact ok368
  · exact ok611
  · exact ok206
  · exact ok449
  · exact ok692
  · exact ok71
  · exact ok314
  · exact ok557
  · exact ok152
  · exact ok395
  · exact ok638
  · exact ok233
  · exact ok476
  · exact ok719
  · exact ok26
  · exact ok269
  · exact ok512
  · exact ok107
  · exact ok350
  · exact ok593
  · exact ok188
  · exact ok431
  · exact ok674
  · exact ok53
  · exact ok296
  · exact ok539
  · exact ok134
  · exact ok377
  · exact ok620
  · exact ok215
  · exact ok458
  · exact ok701
  · exact ok80
  · exact ok323
  · exact ok566
  · exact ok161
  · exact ok404
  · exact ok647
  · exact ok242
  · exact ok485
  · exact ok728

lemma code_lt (v : ℝ) : code v < 3 := by unfold code; split_ifs <;> norm_num

def xf (x1 x2 x3 x4 x5 x6 : ℝ) : ℕ → ℝ
  | 0 => x1 | 1 => x2 | 2 => x3 | 3 => x4 | 4 => x5 | 5 => x6 | _ => 0

lemma pv_QH (s x1 x2 x3 x4 x5 x6 : ℝ) :
    pval s (xf x1 x2 x3 x4 x5 x6) (polys.getD 0 []) = QH s x1 x2 x3 x4 x5 x6 := by
  simp [pval, tval, polys, PH, QH, Finset.prod_range_succ, xf]; ring

lemma pv_F3 (s x1 x2 x3 x4 x5 x6 : ℝ) :
    pval s (xf x1 x2 x3 x4 x5 x6) (polys.getD 1 []) = F3 s x1 x2 x3 x4 x5 x6 := by
  simp [pval, tval, polys, PF3, F3, Finset.prod_range_succ, xf]; ring

lemma pv_F4 (s x1 x2 x3 x4 x5 x6 : ℝ) :
    pval s (xf x1 x2 x3 x4 x5 x6) (polys.getD 2 []) = F4 s x1 x2 x3 x4 x5 x6 := by
  simp [pval, tval, polys, PF4, F4, Finset.prod_range_succ, xf]; ring

lemma pv_F5 (s x1 x2 x3 x4 x5 x6 : ℝ) :
    pval s (xf x1 x2 x3 x4 x5 x6) (polys.getD 3 []) = F5 s x1 x2 x3 x4 x5 x6 := by
  simp [pval, tval, polys, PF5, F5, Finset.prod_range_succ, xf]; ring

lemma pv_F6 (s x1 x2 x3 x4 x5 x6 : ℝ) :
    pval s (xf x1 x2 x3 x4 x5 x6) (polys.getD 4 []) = F6 s x1 x2 x3 x4 x5 x6 := by
  simp [pval, tval, polys, PF6, F6, Finset.prod_range_succ, xf]; ring

lemma pv_QA (s x1 x2 x3 x4 x5 x6 : ℝ) :
    pval s (xf x1 x2 x3 x4 x5 x6) (polys.getD 5 []) = QA s x1 x2 x3 x4 x5 x6 := by
  simp [pval, tval, polys, PA, QA, Finset.prod_range_succ, xf]; ring

lemma pv_QG (s x1 x2 x3 x4 x5 x6 : ℝ) :
    pval s (xf x1 x2 x3 x4 x5 x6) (polys.getD 6 []) = QG s x1 x2 x3 x4 x5 x6 := by
  simp [pval, tval, polys, PG, QG, Finset.prod_range_succ, xf]; ring


/-- **Main theorem.** Joswig–Witte, *Products of foldable triangulations* (Adv. Math. 2007),
Problem prob:C6: the real variety of F_{C6,0,s}, …, F_{C6,6,s} is empty for all s ∈ (0, s₀],
with the explicit value s₀ = 12⁻³⁵. -/
theorem joswig_witte_C6 : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
    ∀ x1 x2 x3 x4 x5 x6 : ℝ, ¬ (F0 s x1 x2 x3 x4 x5 x6 = 0 ∧ F1 s x1 x2 x3 x4 x5 x6 = 0 ∧
      F2 s x1 x2 x3 x4 x5 x6 = 0 ∧ F3 s x1 x2 x3 x4 x5 x6 = 0 ∧ F4 s x1 x2 x3 x4 x5 x6 = 0 ∧
      F5 s x1 x2 x3 x4 x5 x6 = 0 ∧ F6 s x1 x2 x3 x4 x5 x6 = 0) := by
  refine ⟨(1 / 12) ^ NN, by positivity, ?_⟩
  intro s hs hs0 x1 x2 x3 x4 x5 x6 ⟨h0, h1, h2, h3, h4, h5, h6⟩
  set x := xf x1 x2 x3 x4 x5 x6 with hx
  set pat : List ℕ := [code x1, code x2, code x3, code x4, code x5, code x6] with hpatdef
  have hpat : ∀ i < 6, pat.getD i 0 = code (x i) := by
    intro i hi; interval_cases i <;> rfl
  -- the factored system
  have hH : QH s x1 x2 x3 x4 x5 x6 = 0 := by
    by_cases h5' : x5 = 0
    · rw [iF0] at h0
      linear_combination h0 - s ^ 2 * x6 * QA s x1 x2 x3 x4 x5 x6 * h5'
    · rw [iF2] at h2; exact (mul_eq_zero.mp h2).resolve_left h5'
  have hA : x6 ≠ 0 → QA s x1 x2 x3 x4 x5 x6 = 0 := by
    intro h6'
    by_cases h5' : x5 = 0
    · rw [iF1] at h1
      have e : x6 * QA s x1 x2 x3 x4 x5 x6 = 0 := by
        linear_combination h1 - QG s x1 x2 x3 x4 x5 x6 * h5'
      exact (mul_eq_zero.mp e).resolve_left h6'
    · rw [iF0, hH] at h0
      have : s ^ 2 * x5 * x6 ≠ 0 := by positivity
      simpa [this] using h0
  have hG : x5 ≠ 0 → QG s x1 x2 x3 x4 x5 x6 = 0 := by
    intro h5'
    rw [iF1] at h1
    by_cases h6' : x6 = 0
    · have e : x5 * QG s x1 x2 x3 x4 x5 x6 = 0 := by
        linear_combination h1 - QA s x1 x2 x3 x4 x5 x6 * h6'
      exact (mul_eq_zero.mp e).resolve_left h5'
    · rw [hA h6'] at h1; simpa [h5'] using h1
  have hsol : ∀ j, sysj pat j = true → pval s x (polys.getD j []) = 0 := by
    intro j hj
    simp only [sysj, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at hj
    rcases hj with (hj | ⟨rfl, hj⟩) | ⟨rfl, hj⟩
    · interval_cases j
      · rw [pv_QH]; exact hH
      · rw [pv_F3]; exact h3
      · rw [pv_F4]; exact h4
      · rw [pv_F5]; exact h5
      · rw [pv_F6]; exact h6
    · rw [pv_QA]; exact hA (code_ne_zero hj)
    · rw [pv_QG]; exact hG (code_ne_zero hj)
  have hsmall : Real.log s ≤ -(NN : ℝ) * Real.log 12 := by
    have := Real.log_le_log hs hs0
    rw [Real.log_pow, one_div, Real.log_inv] at this
    linarith
  exact check_sound NN hs hpat hsmall hsol 100 [] [] _
    (all_ok ⟨code x1, code_lt _⟩ ⟨code x2, code_lt _⟩ ⟨code x3, code_lt _⟩ ⟨code x4, code_lt _⟩
      ⟨code x5, code_lt _⟩ ⟨code x6, code_lt _⟩) (by simp) (by simp)

end JW6
#print axioms JW6.joswig_witte_C6

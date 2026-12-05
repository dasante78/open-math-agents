import SmoothFive
namespace SmoothWindow.Ten
open Finset OMA.S_oeis_a325480

lemma membership {m n : ℕ} (hp : 0 < m) (h : (componentFactors m n).card ≤ n) : m∈S n := by
  refine ⟨hp,(card_le_card ?_).trans h⟩
  intro p pr
  obtain ⟨pp,dvd,_⟩ := Nat.mem_primeFactors.mp pr
  obtain ⟨j,mem,d⟩ := (pp.prime.dvd_finset_prod_iff _).mp dvd
  exact mem_biUnion.mpr ⟨j,mem,Nat.mem_primeFactors.mpr ⟨pp,d,by omega⟩⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem table_7_49 : ∀ k : Fin 40, 7 < (componentFactors (49+k.val) 7).card := by decide +kernel
private theorem table_7_89 : ∀ k : Fin 40, 7 < (componentFactors (89+k.val) 7).card := by decide +kernel
private theorem table_7_129 : ∀ k : Fin 40, 7 < (componentFactors (129+k.val) 7).card := by decide +kernel
private theorem table_7_169 : ∀ k : Fin 40, 7 < (componentFactors (169+k.val) 7).card := by decide +kernel
private theorem table_7_209 : ∀ k : Fin 40, 7 < (componentFactors (209+k.val) 7).card := by decide +kernel
private theorem table_7_249 : ∀ k : Fin 40, 7 < (componentFactors (249+k.val) 7).card := by decide +kernel
private theorem table_7_289 : ∀ k : Fin 40, 7 < (componentFactors (289+k.val) 7).card := by decide +kernel
private theorem table_7_329 : ∀ k : Fin 40, 7 < (componentFactors (329+k.val) 7).card := by decide +kernel
private theorem table_7_369 : ∀ k : Fin 40, 7 < (componentFactors (369+k.val) 7).card := by decide +kernel
private theorem table_7_409 : ∀ k : Fin 40, 7 < (componentFactors (409+k.val) 7).card := by decide +kernel
private theorem table_7_449 : ∀ k : Fin 40, 7 < (componentFactors (449+k.val) 7).card := by decide +kernel
private theorem table_7_489 : ∀ k : Fin 40, 7 < (componentFactors (489+k.val) 7).card := by decide +kernel
private theorem table_7_529 : ∀ k : Fin 40, 7 < (componentFactors (529+k.val) 7).card := by decide +kernel
private theorem table_7_569 : ∀ k : Fin 40, 7 < (componentFactors (569+k.val) 7).card := by decide +kernel
private theorem table_7_609 : ∀ k : Fin 40, 7 < (componentFactors (609+k.val) 7).card := by decide +kernel
private theorem table_7_649 : ∀ k : Fin 40, 7 < (componentFactors (649+k.val) 7).card := by decide +kernel
private theorem table_7_689 : ∀ k : Fin 40, 7 < (componentFactors (689+k.val) 7).card := by decide +kernel
private theorem table_7_729 : ∀ k : Fin 1, 7 < (componentFactors (729+k.val) 7).card := by decide +kernel
theorem upper7 {m : ℕ} (lo : 49 ≤ m) (hi : m ≤ 729) : 7 < (componentFactors m 7).card := by
  by_cases v49 : m < 89
  · simpa only [show 49+(m-49)=m by omega] using (table_7_49 ⟨m-49, by omega⟩)
  by_cases v89 : m < 129
  · simpa only [show 89+(m-89)=m by omega] using (table_7_89 ⟨m-89, by omega⟩)
  by_cases v129 : m < 169
  · simpa only [show 129+(m-129)=m by omega] using (table_7_129 ⟨m-129, by omega⟩)
  by_cases v169 : m < 209
  · simpa only [show 169+(m-169)=m by omega] using (table_7_169 ⟨m-169, by omega⟩)
  by_cases v209 : m < 249
  · simpa only [show 209+(m-209)=m by omega] using (table_7_209 ⟨m-209, by omega⟩)
  by_cases v249 : m < 289
  · simpa only [show 249+(m-249)=m by omega] using (table_7_249 ⟨m-249, by omega⟩)
  by_cases v289 : m < 329
  · simpa only [show 289+(m-289)=m by omega] using (table_7_289 ⟨m-289, by omega⟩)
  by_cases v329 : m < 369
  · simpa only [show 329+(m-329)=m by omega] using (table_7_329 ⟨m-329, by omega⟩)
  by_cases v369 : m < 409
  · simpa only [show 369+(m-369)=m by omega] using (table_7_369 ⟨m-369, by omega⟩)
  by_cases v409 : m < 449
  · simpa only [show 409+(m-409)=m by omega] using (table_7_409 ⟨m-409, by omega⟩)
  by_cases v449 : m < 489
  · simpa only [show 449+(m-449)=m by omega] using (table_7_449 ⟨m-449, by omega⟩)
  by_cases v489 : m < 529
  · simpa only [show 489+(m-489)=m by omega] using (table_7_489 ⟨m-489, by omega⟩)
  by_cases v529 : m < 569
  · simpa only [show 529+(m-529)=m by omega] using (table_7_529 ⟨m-529, by omega⟩)
  by_cases v569 : m < 609
  · simpa only [show 569+(m-569)=m by omega] using (table_7_569 ⟨m-569, by omega⟩)
  by_cases v609 : m < 649
  · simpa only [show 609+(m-609)=m by omega] using (table_7_609 ⟨m-609, by omega⟩)
  by_cases v649 : m < 689
  · simpa only [show 649+(m-649)=m by omega] using (table_7_649 ⟨m-649, by omega⟩)
  by_cases v689 : m < 729
  · simpa only [show 689+(m-689)=m by omega] using (table_7_689 ⟨m-689, by omega⟩)
  by_cases v729 : m < 730
  · simpa only [show 729+(m-729)=m by omega] using (table_7_729 ⟨m-729, by omega⟩)
  omega
theorem mem7 : 48 ∈ S 7 := membership (by decide) (by decide +kernel)
private theorem table_8_50 : ∀ k : Fin 40, 8 < (componentFactors (50+k.val) 8).card := by decide +kernel
private theorem table_8_90 : ∀ k : Fin 40, 8 < (componentFactors (90+k.val) 8).card := by decide +kernel
private theorem table_8_130 : ∀ k : Fin 40, 8 < (componentFactors (130+k.val) 8).card := by decide +kernel
private theorem table_8_170 : ∀ k : Fin 40, 8 < (componentFactors (170+k.val) 8).card := by decide +kernel
private theorem table_8_210 : ∀ k : Fin 40, 8 < (componentFactors (210+k.val) 8).card := by decide +kernel
private theorem table_8_250 : ∀ k : Fin 40, 8 < (componentFactors (250+k.val) 8).card := by decide +kernel
private theorem table_8_290 : ∀ k : Fin 40, 8 < (componentFactors (290+k.val) 8).card := by decide +kernel
private theorem table_8_330 : ∀ k : Fin 40, 8 < (componentFactors (330+k.val) 8).card := by decide +kernel
private theorem table_8_370 : ∀ k : Fin 40, 8 < (componentFactors (370+k.val) 8).card := by decide +kernel
private theorem table_8_410 : ∀ k : Fin 40, 8 < (componentFactors (410+k.val) 8).card := by decide +kernel
private theorem table_8_450 : ∀ k : Fin 40, 8 < (componentFactors (450+k.val) 8).card := by decide +kernel
private theorem table_8_490 : ∀ k : Fin 40, 8 < (componentFactors (490+k.val) 8).card := by decide +kernel
private theorem table_8_530 : ∀ k : Fin 40, 8 < (componentFactors (530+k.val) 8).card := by decide +kernel
private theorem table_8_570 : ∀ k : Fin 40, 8 < (componentFactors (570+k.val) 8).card := by decide +kernel
private theorem table_8_610 : ∀ k : Fin 40, 8 < (componentFactors (610+k.val) 8).card := by decide +kernel
private theorem table_8_650 : ∀ k : Fin 40, 8 < (componentFactors (650+k.val) 8).card := by decide +kernel
private theorem table_8_690 : ∀ k : Fin 40, 8 < (componentFactors (690+k.val) 8).card := by decide +kernel
theorem upper8 {m : ℕ} (lo : 50 ≤ m) (hi : m ≤ 729) : 8 < (componentFactors m 8).card := by
  by_cases v50 : m < 90
  · simpa only [show 50+(m-50)=m by omega] using (table_8_50 ⟨m-50, by omega⟩)
  by_cases v90 : m < 130
  · simpa only [show 90+(m-90)=m by omega] using (table_8_90 ⟨m-90, by omega⟩)
  by_cases v130 : m < 170
  · simpa only [show 130+(m-130)=m by omega] using (table_8_130 ⟨m-130, by omega⟩)
  by_cases v170 : m < 210
  · simpa only [show 170+(m-170)=m by omega] using (table_8_170 ⟨m-170, by omega⟩)
  by_cases v210 : m < 250
  · simpa only [show 210+(m-210)=m by omega] using (table_8_210 ⟨m-210, by omega⟩)
  by_cases v250 : m < 290
  · simpa only [show 250+(m-250)=m by omega] using (table_8_250 ⟨m-250, by omega⟩)
  by_cases v290 : m < 330
  · simpa only [show 290+(m-290)=m by omega] using (table_8_290 ⟨m-290, by omega⟩)
  by_cases v330 : m < 370
  · simpa only [show 330+(m-330)=m by omega] using (table_8_330 ⟨m-330, by omega⟩)
  by_cases v370 : m < 410
  · simpa only [show 370+(m-370)=m by omega] using (table_8_370 ⟨m-370, by omega⟩)
  by_cases v410 : m < 450
  · simpa only [show 410+(m-410)=m by omega] using (table_8_410 ⟨m-410, by omega⟩)
  by_cases v450 : m < 490
  · simpa only [show 450+(m-450)=m by omega] using (table_8_450 ⟨m-450, by omega⟩)
  by_cases v490 : m < 530
  · simpa only [show 490+(m-490)=m by omega] using (table_8_490 ⟨m-490, by omega⟩)
  by_cases v530 : m < 570
  · simpa only [show 530+(m-530)=m by omega] using (table_8_530 ⟨m-530, by omega⟩)
  by_cases v570 : m < 610
  · simpa only [show 570+(m-570)=m by omega] using (table_8_570 ⟨m-570, by omega⟩)
  by_cases v610 : m < 650
  · simpa only [show 610+(m-610)=m by omega] using (table_8_610 ⟨m-610, by omega⟩)
  by_cases v650 : m < 690
  · simpa only [show 650+(m-650)=m by omega] using (table_8_650 ⟨m-650, by omega⟩)
  by_cases v690 : m < 730
  · simpa only [show 690+(m-690)=m by omega] using (table_8_690 ⟨m-690, by omega⟩)
  omega
theorem mem8 : 49 ∈ S 8 := membership (by decide) (by decide +kernel)
private theorem table_9_121 : ∀ k : Fin 40, 9 < (componentFactors (121+k.val) 9).card := by decide +kernel
private theorem table_9_161 : ∀ k : Fin 40, 9 < (componentFactors (161+k.val) 9).card := by decide +kernel
private theorem table_9_201 : ∀ k : Fin 40, 9 < (componentFactors (201+k.val) 9).card := by decide +kernel
private theorem table_9_241 : ∀ k : Fin 40, 9 < (componentFactors (241+k.val) 9).card := by decide +kernel
private theorem table_9_281 : ∀ k : Fin 40, 9 < (componentFactors (281+k.val) 9).card := by decide +kernel
private theorem table_9_321 : ∀ k : Fin 40, 9 < (componentFactors (321+k.val) 9).card := by decide +kernel
private theorem table_9_361 : ∀ k : Fin 40, 9 < (componentFactors (361+k.val) 9).card := by decide +kernel
private theorem table_9_401 : ∀ k : Fin 40, 9 < (componentFactors (401+k.val) 9).card := by decide +kernel
private theorem table_9_441 : ∀ k : Fin 40, 9 < (componentFactors (441+k.val) 9).card := by decide +kernel
private theorem table_9_481 : ∀ k : Fin 40, 9 < (componentFactors (481+k.val) 9).card := by decide +kernel
private theorem table_9_521 : ∀ k : Fin 40, 9 < (componentFactors (521+k.val) 9).card := by decide +kernel
private theorem table_9_561 : ∀ k : Fin 40, 9 < (componentFactors (561+k.val) 9).card := by decide +kernel
private theorem table_9_601 : ∀ k : Fin 40, 9 < (componentFactors (601+k.val) 9).card := by decide +kernel
private theorem table_9_641 : ∀ k : Fin 40, 9 < (componentFactors (641+k.val) 9).card := by decide +kernel
private theorem table_9_681 : ∀ k : Fin 40, 9 < (componentFactors (681+k.val) 9).card := by decide +kernel
private theorem table_9_721 : ∀ k : Fin 9, 9 < (componentFactors (721+k.val) 9).card := by decide +kernel
theorem upper9 {m : ℕ} (lo : 121 ≤ m) (hi : m ≤ 729) : 9 < (componentFactors m 9).card := by
  by_cases v121 : m < 161
  · simpa only [show 121+(m-121)=m by omega] using (table_9_121 ⟨m-121, by omega⟩)
  by_cases v161 : m < 201
  · simpa only [show 161+(m-161)=m by omega] using (table_9_161 ⟨m-161, by omega⟩)
  by_cases v201 : m < 241
  · simpa only [show 201+(m-201)=m by omega] using (table_9_201 ⟨m-201, by omega⟩)
  by_cases v241 : m < 281
  · simpa only [show 241+(m-241)=m by omega] using (table_9_241 ⟨m-241, by omega⟩)
  by_cases v281 : m < 321
  · simpa only [show 281+(m-281)=m by omega] using (table_9_281 ⟨m-281, by omega⟩)
  by_cases v321 : m < 361
  · simpa only [show 321+(m-321)=m by omega] using (table_9_321 ⟨m-321, by omega⟩)
  by_cases v361 : m < 401
  · simpa only [show 361+(m-361)=m by omega] using (table_9_361 ⟨m-361, by omega⟩)
  by_cases v401 : m < 441
  · simpa only [show 401+(m-401)=m by omega] using (table_9_401 ⟨m-401, by omega⟩)
  by_cases v441 : m < 481
  · simpa only [show 441+(m-441)=m by omega] using (table_9_441 ⟨m-441, by omega⟩)
  by_cases v481 : m < 521
  · simpa only [show 481+(m-481)=m by omega] using (table_9_481 ⟨m-481, by omega⟩)
  by_cases v521 : m < 561
  · simpa only [show 521+(m-521)=m by omega] using (table_9_521 ⟨m-521, by omega⟩)
  by_cases v561 : m < 601
  · simpa only [show 561+(m-561)=m by omega] using (table_9_561 ⟨m-561, by omega⟩)
  by_cases v601 : m < 641
  · simpa only [show 601+(m-601)=m by omega] using (table_9_601 ⟨m-601, by omega⟩)
  by_cases v641 : m < 681
  · simpa only [show 641+(m-641)=m by omega] using (table_9_641 ⟨m-641, by omega⟩)
  by_cases v681 : m < 721
  · simpa only [show 681+(m-681)=m by omega] using (table_9_681 ⟨m-681, by omega⟩)
  by_cases v721 : m < 730
  · simpa only [show 721+(m-721)=m by omega] using (table_9_721 ⟨m-721, by omega⟩)
  omega
theorem mem9 : 120 ∈ S 9 := membership (by decide) (by decide +kernel)
private theorem table_10_121 : ∀ k : Fin 40, 10 < (componentFactors (121+k.val) 10).card := by decide +kernel
private theorem table_10_161 : ∀ k : Fin 40, 10 < (componentFactors (161+k.val) 10).card := by decide +kernel
private theorem table_10_201 : ∀ k : Fin 40, 10 < (componentFactors (201+k.val) 10).card := by decide +kernel
private theorem table_10_241 : ∀ k : Fin 40, 10 < (componentFactors (241+k.val) 10).card := by decide +kernel
private theorem table_10_281 : ∀ k : Fin 40, 10 < (componentFactors (281+k.val) 10).card := by decide +kernel
private theorem table_10_321 : ∀ k : Fin 40, 10 < (componentFactors (321+k.val) 10).card := by decide +kernel
private theorem table_10_361 : ∀ k : Fin 40, 10 < (componentFactors (361+k.val) 10).card := by decide +kernel
private theorem table_10_401 : ∀ k : Fin 40, 10 < (componentFactors (401+k.val) 10).card := by decide +kernel
private theorem table_10_441 : ∀ k : Fin 40, 10 < (componentFactors (441+k.val) 10).card := by decide +kernel
private theorem table_10_481 : ∀ k : Fin 40, 10 < (componentFactors (481+k.val) 10).card := by decide +kernel
private theorem table_10_521 : ∀ k : Fin 40, 10 < (componentFactors (521+k.val) 10).card := by decide +kernel
private theorem table_10_561 : ∀ k : Fin 40, 10 < (componentFactors (561+k.val) 10).card := by decide +kernel
private theorem table_10_601 : ∀ k : Fin 40, 10 < (componentFactors (601+k.val) 10).card := by decide +kernel
private theorem table_10_641 : ∀ k : Fin 40, 10 < (componentFactors (641+k.val) 10).card := by decide +kernel
private theorem table_10_681 : ∀ k : Fin 40, 10 < (componentFactors (681+k.val) 10).card := by decide +kernel
private theorem table_10_721 : ∀ k : Fin 9, 10 < (componentFactors (721+k.val) 10).card := by decide +kernel
theorem upper10 {m : ℕ} (lo : 121 ≤ m) (hi : m ≤ 729) : 10 < (componentFactors m 10).card := by
  by_cases v121 : m < 161
  · simpa only [show 121+(m-121)=m by omega] using (table_10_121 ⟨m-121, by omega⟩)
  by_cases v161 : m < 201
  · simpa only [show 161+(m-161)=m by omega] using (table_10_161 ⟨m-161, by omega⟩)
  by_cases v201 : m < 241
  · simpa only [show 201+(m-201)=m by omega] using (table_10_201 ⟨m-201, by omega⟩)
  by_cases v241 : m < 281
  · simpa only [show 241+(m-241)=m by omega] using (table_10_241 ⟨m-241, by omega⟩)
  by_cases v281 : m < 321
  · simpa only [show 281+(m-281)=m by omega] using (table_10_281 ⟨m-281, by omega⟩)
  by_cases v321 : m < 361
  · simpa only [show 321+(m-321)=m by omega] using (table_10_321 ⟨m-321, by omega⟩)
  by_cases v361 : m < 401
  · simpa only [show 361+(m-361)=m by omega] using (table_10_361 ⟨m-361, by omega⟩)
  by_cases v401 : m < 441
  · simpa only [show 401+(m-401)=m by omega] using (table_10_401 ⟨m-401, by omega⟩)
  by_cases v441 : m < 481
  · simpa only [show 441+(m-441)=m by omega] using (table_10_441 ⟨m-441, by omega⟩)
  by_cases v481 : m < 521
  · simpa only [show 481+(m-481)=m by omega] using (table_10_481 ⟨m-481, by omega⟩)
  by_cases v521 : m < 561
  · simpa only [show 521+(m-521)=m by omega] using (table_10_521 ⟨m-521, by omega⟩)
  by_cases v561 : m < 601
  · simpa only [show 561+(m-561)=m by omega] using (table_10_561 ⟨m-561, by omega⟩)
  by_cases v601 : m < 641
  · simpa only [show 601+(m-601)=m by omega] using (table_10_601 ⟨m-601, by omega⟩)
  by_cases v641 : m < 681
  · simpa only [show 641+(m-641)=m by omega] using (table_10_641 ⟨m-641, by omega⟩)
  by_cases v681 : m < 721
  · simpa only [show 681+(m-681)=m by omega] using (table_10_681 ⟨m-681, by omega⟩)
  by_cases v721 : m < 730
  · simpa only [show 721+(m-721)=m by omega] using (table_10_721 ⟨m-721, by omega⟩)
  omega
theorem mem10 : 120 ∈ S 10 := membership (by decide) (by decide +kernel)
#print axioms upper10
end SmoothWindow.Ten

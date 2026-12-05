import SmoothFive
namespace SmoothWindow
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem table_46 : ∀ k : Fin 24, 6 < (componentFactors (46+k.val) 6).card := by decide +kernel
private theorem table_70 : ∀ k : Fin 24, 6 < (componentFactors (70+k.val) 6).card := by decide +kernel
private theorem table_94 : ∀ k : Fin 24, 6 < (componentFactors (94+k.val) 6).card := by decide +kernel
private theorem table_118 : ∀ k : Fin 24, 6 < (componentFactors (118+k.val) 6).card := by decide +kernel
private theorem table_142 : ∀ k : Fin 24, 6 < (componentFactors (142+k.val) 6).card := by decide +kernel
private theorem table_166 : ∀ k : Fin 24, 6 < (componentFactors (166+k.val) 6).card := by decide +kernel
private theorem table_190 : ∀ k : Fin 24, 6 < (componentFactors (190+k.val) 6).card := by decide +kernel
private theorem table_214 : ∀ k : Fin 24, 6 < (componentFactors (214+k.val) 6).card := by decide +kernel
private theorem table_238 : ∀ k : Fin 24, 6 < (componentFactors (238+k.val) 6).card := by decide +kernel
private theorem table_262 : ∀ k : Fin 24, 6 < (componentFactors (262+k.val) 6).card := by decide +kernel
private theorem table_286 : ∀ k : Fin 24, 6 < (componentFactors (286+k.val) 6).card := by decide +kernel
private theorem table_310 : ∀ k : Fin 24, 6 < (componentFactors (310+k.val) 6).card := by decide +kernel
private theorem table_334 : ∀ k : Fin 24, 6 < (componentFactors (334+k.val) 6).card := by decide +kernel
private theorem table_358 : ∀ k : Fin 24, 6 < (componentFactors (358+k.val) 6).card := by decide +kernel
private theorem table_382 : ∀ k : Fin 24, 6 < (componentFactors (382+k.val) 6).card := by decide +kernel
private theorem table_406 : ∀ k : Fin 24, 6 < (componentFactors (406+k.val) 6).card := by decide +kernel
private theorem table_430 : ∀ k : Fin 24, 6 < (componentFactors (430+k.val) 6).card := by decide +kernel
private theorem table_454 : ∀ k : Fin 24, 6 < (componentFactors (454+k.val) 6).card := by decide +kernel
private theorem table_478 : ∀ k : Fin 24, 6 < (componentFactors (478+k.val) 6).card := by decide +kernel
private theorem table_502 : ∀ k : Fin 24, 6 < (componentFactors (502+k.val) 6).card := by decide +kernel
private theorem table_526 : ∀ k : Fin 24, 6 < (componentFactors (526+k.val) 6).card := by decide +kernel
private theorem table_550 : ∀ k : Fin 24, 6 < (componentFactors (550+k.val) 6).card := by decide +kernel
private theorem table_574 : ∀ k : Fin 24, 6 < (componentFactors (574+k.val) 6).card := by decide +kernel
private theorem table_598 : ∀ k : Fin 24, 6 < (componentFactors (598+k.val) 6).card := by decide +kernel
private theorem table_622 : ∀ k : Fin 24, 6 < (componentFactors (622+k.val) 6).card := by decide +kernel
private theorem table_646 : ∀ k : Fin 24, 6 < (componentFactors (646+k.val) 6).card := by decide +kernel
private theorem table_670 : ∀ k : Fin 24, 6 < (componentFactors (670+k.val) 6).card := by decide +kernel
private theorem table_694 : ∀ k : Fin 24, 6 < (componentFactors (694+k.val) 6).card := by decide +kernel
private theorem table_718 : ∀ k : Fin 24, 6 < (componentFactors (718+k.val) 6).card := by decide +kernel
private theorem table_742 : ∀ k : Fin 24, 6 < (componentFactors (742+k.val) 6).card := by decide +kernel
private theorem table_766 : ∀ k : Fin 24, 6 < (componentFactors (766+k.val) 6).card := by decide +kernel
private theorem table_790 : ∀ k : Fin 24, 6 < (componentFactors (790+k.val) 6).card := by decide +kernel
private theorem table_814 : ∀ k : Fin 12, 6 < (componentFactors (814+k.val) 6).card := by decide +kernel
theorem six_table {m : ℕ} (lo : 46 ≤ m) (hi : m ≤ 825) : 6 < (componentFactors m 6).card := by
  by_cases v46 : m < 70
  · simpa only [show 46+(m-46)=m by omega] using (table_46 ⟨m-46, by omega⟩)
  by_cases v70 : m < 94
  · simpa only [show 70+(m-70)=m by omega] using (table_70 ⟨m-70, by omega⟩)
  by_cases v94 : m < 118
  · simpa only [show 94+(m-94)=m by omega] using (table_94 ⟨m-94, by omega⟩)
  by_cases v118 : m < 142
  · simpa only [show 118+(m-118)=m by omega] using (table_118 ⟨m-118, by omega⟩)
  by_cases v142 : m < 166
  · simpa only [show 142+(m-142)=m by omega] using (table_142 ⟨m-142, by omega⟩)
  by_cases v166 : m < 190
  · simpa only [show 166+(m-166)=m by omega] using (table_166 ⟨m-166, by omega⟩)
  by_cases v190 : m < 214
  · simpa only [show 190+(m-190)=m by omega] using (table_190 ⟨m-190, by omega⟩)
  by_cases v214 : m < 238
  · simpa only [show 214+(m-214)=m by omega] using (table_214 ⟨m-214, by omega⟩)
  by_cases v238 : m < 262
  · simpa only [show 238+(m-238)=m by omega] using (table_238 ⟨m-238, by omega⟩)
  by_cases v262 : m < 286
  · simpa only [show 262+(m-262)=m by omega] using (table_262 ⟨m-262, by omega⟩)
  by_cases v286 : m < 310
  · simpa only [show 286+(m-286)=m by omega] using (table_286 ⟨m-286, by omega⟩)
  by_cases v310 : m < 334
  · simpa only [show 310+(m-310)=m by omega] using (table_310 ⟨m-310, by omega⟩)
  by_cases v334 : m < 358
  · simpa only [show 334+(m-334)=m by omega] using (table_334 ⟨m-334, by omega⟩)
  by_cases v358 : m < 382
  · simpa only [show 358+(m-358)=m by omega] using (table_358 ⟨m-358, by omega⟩)
  by_cases v382 : m < 406
  · simpa only [show 382+(m-382)=m by omega] using (table_382 ⟨m-382, by omega⟩)
  by_cases v406 : m < 430
  · simpa only [show 406+(m-406)=m by omega] using (table_406 ⟨m-406, by omega⟩)
  by_cases v430 : m < 454
  · simpa only [show 430+(m-430)=m by omega] using (table_430 ⟨m-430, by omega⟩)
  by_cases v454 : m < 478
  · simpa only [show 454+(m-454)=m by omega] using (table_454 ⟨m-454, by omega⟩)
  by_cases v478 : m < 502
  · simpa only [show 478+(m-478)=m by omega] using (table_478 ⟨m-478, by omega⟩)
  by_cases v502 : m < 526
  · simpa only [show 502+(m-502)=m by omega] using (table_502 ⟨m-502, by omega⟩)
  by_cases v526 : m < 550
  · simpa only [show 526+(m-526)=m by omega] using (table_526 ⟨m-526, by omega⟩)
  by_cases v550 : m < 574
  · simpa only [show 550+(m-550)=m by omega] using (table_550 ⟨m-550, by omega⟩)
  by_cases v574 : m < 598
  · simpa only [show 574+(m-574)=m by omega] using (table_574 ⟨m-574, by omega⟩)
  by_cases v598 : m < 622
  · simpa only [show 598+(m-598)=m by omega] using (table_598 ⟨m-598, by omega⟩)
  by_cases v622 : m < 646
  · simpa only [show 622+(m-622)=m by omega] using (table_622 ⟨m-622, by omega⟩)
  by_cases v646 : m < 670
  · simpa only [show 646+(m-646)=m by omega] using (table_646 ⟨m-646, by omega⟩)
  by_cases v670 : m < 694
  · simpa only [show 670+(m-670)=m by omega] using (table_670 ⟨m-670, by omega⟩)
  by_cases v694 : m < 718
  · simpa only [show 694+(m-694)=m by omega] using (table_694 ⟨m-694, by omega⟩)
  by_cases v718 : m < 742
  · simpa only [show 718+(m-718)=m by omega] using (table_718 ⟨m-718, by omega⟩)
  by_cases v742 : m < 766
  · simpa only [show 742+(m-742)=m by omega] using (table_742 ⟨m-742, by omega⟩)
  by_cases v766 : m < 790
  · simpa only [show 766+(m-766)=m by omega] using (table_766 ⟨m-766, by omega⟩)
  by_cases v790 : m < 814
  · simpa only [show 790+(m-790)=m by omega] using (table_790 ⟨m-790, by omega⟩)
  by_cases v814 : m < 826
  · simpa only [show 814+(m-814)=m by omega] using (table_814 ⟨m-814, by omega⟩)
  omega
#print axioms six_table
end SmoothWindow

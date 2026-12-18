/-
  QldpcFormal/Cert90.lean
  Pure Init-only Lean 4.34.0 machine-checked formal certificate for
  [[90, 8, 10]] (90-8-10.json, checks_sha256: 26ab836d65362e3010d5708a75d33e22113b88343ae9abe2f4996a6fb1d3557b).
  Zero Mathlib, zero sorry, zero native_decide, zero Lean.ofReduceBool.
-/
import QldpcFormal.Core
import QldpcFormal.Cert90Data

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QldpcFormal.Cert90

open QldpcFormal

theorem h_commute_bool : cssCommuteBool HX HZ = true := by decide
theorem h_commute : CssCommute HX HZ := cssCommute_of_bool h_commute_bool

theorem h_tables0_bool : tablesMatchBool 90 45 45 3 HX HZ cmtZ0 cctZ0 qmtZ0 cmtX0 = true := by decide
theorem h_tables0 : TablesMatch 90 45 45 3 HX HZ cmtZ0 cctZ0 qmtZ0 cmtX0 := tablesMatch_of_bool h_tables0_bool

theorem h_oddZ_bool : checkRangeBool 90 (fun q => Nat.beq (colCount HZ q % 2) 1) = true := by decide
theorem h_oddZ : ∀ q, q < 90 → colCount HZ q % 2 = 1 := by
  intro q hq
  have h := checkRangeBool_true 90 _ h_oddZ_bool q hq
  exact Nat.eq_of_beq_eq_true h

theorem h_autGens_bool :
    autGens.all (fun p => isPermBool 90 p && preservesRowsBool p HX HX && preservesRowsBool p HZ HZ) = true := by
  decide

theorem h_autGens :
    ∀ p ∈ autGens, IsPerm 90 p.f p.finv ∧ PreservesRows 90 p.f HX HX ∧ PreservesRows 90 p.f HZ HZ := by
  intro p hp
  have h := List.all_eq_true.mp h_autGens_bool p hp
  simp only [Bool.and_eq_true] at h
  have hpPerm := isPerm_of_bool 90 p h.1.1
  exact ⟨hpPerm, preservesRows_of_bool hpPerm h.1.2, preservesRows_of_bool hpPerm h.2⟩

theorem h_zx_bool :
    (isPermBool 90 zxSwap && preservesRowsBool zxSwap HX HZ && preservesRowsBool zxSwap HZ HX) = true := by
  decide

theorem h_zx :
    IsPerm 90 zxSwap.f zxSwap.finv ∧ PreservesRows 90 zxSwap.f HX HZ ∧ PreservesRows 90 zxSwap.f HZ HX := by
  have h := h_zx_bool
  simp only [Bool.and_eq_true] at h
  have hpPerm := isPerm_of_bool 90 zxSwap h.1.1
  exact ⟨hpPerm, preservesRows_of_bool hpPerm h.1.2, preservesRows_of_bool hpPerm h.2⟩

theorem h_rrefX_bool : rrefWitnessOk 90 41 HX rrefBX pivsX coeffsBX = true := by decide
theorem h_rankX : HasExactRank 90 HX 41 := hasExactRank_of_rref h_rrefX_bool

theorem h_rrefZ_bool : rrefWitnessOk 90 41 HZ rrefBZ pivsZ coeffsBZ = true := by decide
theorem h_rankZ : HasExactRank 90 HZ 41 := hasExactRank_of_rref h_rrefZ_bool

theorem h_tables1_bool : tablesMatchBool 90 45 45 3 HX1 HZ1 cmtZ1 cctZ1 qmtZ1 cmtX1 = true := by decide
theorem h_tables1 : TablesMatch 90 45 45 3 HX1 HZ1 cmtZ1 cctZ1 qmtZ1 cmtX1 := tablesMatch_of_bool h_tables1_bool

theorem h_orbits_bool :
    checkRangeBool 90 (fun q =>
      Nat.beq (applyWordIdx autGens (orbitWords.getD q []) 0) q ||
      Nat.beq (applyWordIdx autGens (orbitWords.getD q []) 45) q) = true := by
  decide

theorem h_orbits : ∀ q, q < 90 →
    applyWordIdx autGens (orbitWords.getD q []) 0 = q ∨
    applyWordIdx autGens (orbitWords.getD q []) 45 = q := by
  intro q hq
  have h := checkRangeBool_true 90 _ h_orbits_bool q hq
  simp only [Bool.or_eq_true, Nat.beq_eq] at h
  exact h

theorem h_swap_bool :
    (isPermBool 90 swapA && preservesRowsBool swapA HX HX1 && preservesRowsBool swapA HZ HZ1 && Nat.beq (swapA.f 0) 45) = true := by
  decide

theorem h_swap :
    IsPerm 90 swapA.f swapA.finv ∧ PreservesRows 90 swapA.f HX HX1 ∧ PreservesRows 90 swapA.f HZ HZ1 ∧ swapA.f 0 = 45 := by
  have h := h_swap_bool
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  have hpPerm := isPerm_of_bool 90 swapA h.1.1.1
  exact ⟨hpPerm, preservesRows_of_bool hpPerm h.1.1.2, preservesRows_of_bool hpPerm h.1.2, h.2⟩

theorem h_replay0 :
    (replayLoop 45 45 3 cmtZ0 cctZ0 qmtZ0 cmtX0 256 0 0 1 ((Nat.shiftLeft 1 90) - 2)
      (getTable qmtZ0 mask128 128 0) 7 0 0 stream0).isOk = true := by
  decide

theorem h_replay1 :
    (replayLoop 45 45 3 cmtZ1 cctZ1 qmtZ1 cmtX1 256 0 0 1 ((Nat.shiftLeft 1 90) - 2)
      (getTable qmtZ1 mask128 128 0) 7 0 0 stream1).isOk = true := by
  decide

theorem h_dist_lb :
    (∀ v : Vec, IsLogical 90 HX HZ v → 10 ≤ hammingWeight 90 v) ∧
    (∀ v : Vec, IsLogical 90 HZ HX v → 10 ≤ hammingWeight 90 v) :=
  css_exact_distance_of_two_streams (a1 := 45) (W := 8) (fuel := 256)
    (by decide) (by decide) (by decide)
    h_commute h_tables0 h_tables1 h_oddZ h_autGens h_orbits h_swap h_zx h_replay0 h_replay1

theorem h_witnessX_ker_bool : HZ.all (fun r => !rowParity r (rowVec witnessX)) = true := by decide
theorem h_witnessX_wt : hammingWeight 90 (rowVec witnessX) = 10 := by decide
theorem h_witnessX_mismatch :
    rowVec witnessX mismatchX ≠ xorComb rrefBX (pivsX.map (fun p => rowVec witnessX p)) mismatchX := by decide

theorem h_witnessX_logical : IsLogical 90 HX HZ (rowVec witnessX) := by
  refine ⟨fun r hr => ?_, not_inRowSpace_of_rref_mismatch h_rrefX_bool mismatchX (by decide) h_witnessX_mismatch⟩
  have h := List.all_eq_true.mp h_witnessX_ker_bool r hr
  simpa using h

theorem h_witnessZ_ker_bool : HX.all (fun r => !rowParity r (rowVec witnessZ)) = true := by decide
theorem h_witnessZ_wt : hammingWeight 90 (rowVec witnessZ) = 10 := by decide
theorem h_witnessZ_mismatch :
    rowVec witnessZ mismatchZ ≠ xorComb rrefBZ (pivsZ.map (fun p => rowVec witnessZ p)) mismatchZ := by decide

theorem h_witnessZ_logical : IsLogical 90 HZ HX (rowVec witnessZ) := by
  refine ⟨fun r hr => ?_, not_inRowSpace_of_rref_mismatch h_rrefZ_bool mismatchZ (by decide) h_witnessZ_mismatch⟩
  have h := List.all_eq_true.mp h_witnessZ_ker_bool r hr
  simpa using h

theorem bb_90_8_10_exact_css_certificate :
    CssCommute HX HZ ∧
    HasExactRank 90 HX 41 ∧
    HasExactRank 90 HZ 41 ∧
    (∀ v : Vec, IsLogical 90 HX HZ v → 10 ≤ hammingWeight 90 v) ∧
    (∃ v : Vec, IsLogical 90 HX HZ v ∧ hammingWeight 90 v = 10) ∧
    (∀ v : Vec, IsLogical 90 HZ HX v → 10 ≤ hammingWeight 90 v) ∧
    (∃ v : Vec, IsLogical 90 HZ HX v ∧ hammingWeight 90 v = 10) :=
  ⟨h_commute,
   h_rankX,
   h_rankZ,
   h_dist_lb.1,
   ⟨rowVec witnessX, h_witnessX_logical, h_witnessX_wt⟩,
   h_dist_lb.2,
   ⟨rowVec witnessZ, h_witnessZ_logical, h_witnessZ_wt⟩⟩

#print axioms bb_90_8_10_exact_css_certificate

end QldpcFormal.Cert90

module

public import FourTermBound.DVDMBins

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



def centered (U : Fiber I d) (v : ℝ) (i j : Pt I.n) :=
  cutoff (DM.read v (value U.C i) (value U.C j))

theorem Setup.cover (S : Setup p w U m k) (hv : 0 < chartWidth (B p) w) :
    ∃ u : Pt d → Pt I.n, ∀ i, indicator (S.active i) ≤
      ∑ z ∈ bins d, centered U (chartWidth (B p) w) (u z) i := by
  have ht (z : Pt d) : ∃ j, ∀ i, code (S.localArg i) = z →
      code (S.localArg i) = code (S.localArg j) := by
    by_cases h : ∃ j, code (S.localArg j) = z
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ hi => hi.trans hj.symm⟩
    exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose u hu using ht
  refine ⟨u,fun i => ?_⟩
  have hn (z : Pt d) (_ : z ∈ bins d) : 0 ≤ centered U (chartWidth (B p) w) (u z) i :=
    (DT.cutoff_cap _).1
  by_cases hi : S.active i
  · apply le_trans _ (single_le_sum hn (S.code_active hv hi))
    have he := hu _ i rfl
    rw [S.local_eq,S.local_eq (u _)] at he
    rw [centered,S.local_eq,code_recenter hv he,indicator,ite_eq_left hi]
  rw [indicator,ite_eq_right hi]
  exact sum_nonneg hn

theorem Setup.spatial (S : Setup p w U m k) (call : Call p C δ w t I f U)
    (hs : U.W.mem S.b) {G : Vec I.n → ℝ}
    (hg : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (hl : Lip G (measureLip p)) :
    avg I.sites (fun i => indicator (S.active i)*G (normalized I i)) ≤
      (9:ℝ)^d * ((S.μ*exp (B p^5) + siteLoss p) * avg I.sites (fun i => G (normalized I i)) +
        siteLoss p) := by
  obtain ⟨u,hu⟩ := S.cover call.dm_prices.hv
  let H (z : Pt d) (i : Pt I.n) := centered U (chartWidth (B p) w) (u z) i * G (normalized I i)
  have hh (i : Pt I.n) (_ : i ∈ I.sites) : indicator (S.active i)*G (normalized I i) ≤
      ∑ z ∈ bins d, H z i := by
    unfold H
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hu i) (hg _).1
  apply (avg.mono hh).trans
  rw [← avg.commute_sum _ _ H,← Nat.cast_ofNat (n:=9),← Nat.cast_pow,← bins_card,
    ← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  have ht := DM.product call.quality (cutoff_window call) call.dm_prices (value U.C (u z)) hg hl
  rw [← pow_mul] at ht
  apply (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) ht)).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (S.cutoff_shift call hs (call.quality.inside _))
    (avg.nonneg (fun _ _ => (hg _).1))) le_rfl

end DT
end FourTerm

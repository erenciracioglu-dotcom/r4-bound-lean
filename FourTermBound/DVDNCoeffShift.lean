module

public import FourTermBound.DVDNPolarScale
public import FourTermBound.DVPeriodicModes
public import FourTermBound.DVDNLiftSeed

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

namespace Chart
variable (A : Chart p w U)
variable {q : ℕ}

abbrev Coeff := DM.Space U.W (Option (Fin A.total))

def coefficients (call : Call p C δ w t I f U) (u : Inputs A) : A.Coeff :=
  DM.lifted call.ranked none (u.1+u.2)

lemma observed (call : Call p C δ w t I f U) (u : Inputs A) (z : Pt A.total) (j : Fin d) :
    DM.readAt (A.coefficients call u).val (A.homogeneous z) j =
      2*(U.C j).eval (A.place u z) := by
  rw [← A.aligned]
  exact DM.read_polar U _ (o:=none) (show A.homogeneous z none = 1 from rfl) j

variable {D : ℕ}

theorem site_shift (call : Call p C δ w t I f U) (hD : 0 < D) (hd : (D:ℝ) ≤ exp (P p^6))
    {Ψ : A.Coeff → ℝ} (hΨ : DM.Profile Ψ D (P p^6))
    {z : Pt A.total} (hz : z ∈ A.box.sites) {Z : A.Coeff}
    (he : DM.readAt Z.val (A.homogeneous z) = 0)
    (g : Pt I.n → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |(A.prior call).apply (fun u => g (A.place u z)*Ψ (A.coefficients call u + Z)) -
      (A.prior call).apply (fun u => g (A.place u z)*Ψ (A.coefficients call u))| ≤
        exp (-(P p^12)) := by
  rw [A.prior_apply,A.prior_apply,avg.commute,avg.commute (A.seeds true) (A.seeds false),
    ← avg.sub]
  apply avg.abs_le (A.seeds_pos call false)
  intro Y _
  have h := (A.mixed_range call).translate_real hD hd hΨ (o:=none) (Or.inl rfl)
    (A.size_point call hz) he g hg Y
  rw [← pow_mul] at h
  simp only [← A.aligned]
  exact h

theorem residue_shift (call : Call p C δ w t I f U) (hD : 0 < D) (hd : (D:ℝ) ≤ exp (P p^6))
    {Ψ : A.Coeff → ℝ} (hΨ : DM.Profile Ψ D (P p^6))
    (hq : 0 < q) (hq' : q ≤ T p) (Z : A.Coeff)
    (G : Inputs A → ℝ) (hg : ∀ u, |G u| ≤ 1)
    (hper : ∀ X Y V : Seed A, G (X + q • V,Y) = G (X,Y)) :
    |(A.prior call).apply (fun u => G u*Ψ (A.coefficients call u + Z)) -
      (A.prior call).apply (fun u => G u*Ψ (A.coefficients call u))| ≤ exp (-(P p^12)) := by
  rw [A.prior_apply,A.prior_apply,avg.commute,avg.commute (A.seeds true) (A.seeds false),
    ← avg.sub]
  apply avg.abs_le (A.seeds_pos call false)
  intro Y _
  have hh : (q:ℝ) ≤ exp (P p^6) :=
    (Nat.cast_le.mpr (show q ≤ 2*q by omega)).trans (modulus_room call hq')
  have h := (A.mixed_range call).periodic_real hD hd hΨ hq hh (fun X => G (X,Y))
    (fun _ => hg _) (fun X V => hper X Y V) Z none Y
  rw [← pow_mul] at h
  exact h

lemma stable (q : ℕ) (X Y V : Seed A) :
    A.residue q (X+q • V,Y) = A.residue q (X,Y) := by
  funext i j
  simp [residue,nsmul_eq_mul]

theorem free_shift (call : Call p C δ w t I f U) (hD : 0 < D) (hd : (D:ℝ) ≤ exp (P p^6))
    {Ψ : A.Coeff → ℝ} (hΨ : DM.Profile Ψ D (P p^6)) (Z : A.Coeff) :
    |(A.prior call).apply (fun u => Ψ (A.coefficients call u + Z)) -
      (A.prior call).apply (fun u => Ψ (A.coefficients call u))| ≤ exp (-(P p^12)) := by
  have ht : 0 < T p := Nat.cast_pos (α:=ℝ) |>.mp (time_pos p)
  simpa only [one_mul] using A.residue_shift call hD hd hΨ ht le_rfl Z (fun _ => 1)
    (fun _ => by norm_num) (fun _ _ _ => rfl)

end Chart
end DN
end FourTerm

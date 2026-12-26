module

public import FourTermBound.DVResidueCount

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

open Matrix

lemma normalize_entry (hp : p.Prime) {v : ℤ} (hv : ¬ (p:ℤ)^e ∣ v) :
    ∃ g w : ℤ, g ≠ 0 ∧ v = g*w ∧ ¬ (p:ℤ) ∣ w ∧ g*p ∣ (p:ℤ)^e := by
  induction e generalizing v with
  | zero => simp at hv
  | succ e ih =>
    by_cases h : (p:ℤ) ∣ v
    · obtain ⟨y,rfl⟩ := h
      have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [pow_succ',mul_dvd_mul_iff_left hp'] at hv
      obtain ⟨g,w,hg,rfl,hw,hd⟩ := ih hv
      exact ⟨p*g,w,mul_ne_zero hp' hg,(mul_assoc _ _ _).symm,hw,
        by rw [mul_assoc,pow_succ']; exact mul_dvd_mul_left _ hd⟩
    · exact ⟨1,v,one_ne_zero,(one_mul _).symm,h,by rw [one_mul]; exact dvd_pow_self _ (by omega)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma separated_det (hp : p.Prime) (M : Matrix ι ι ℤ)
    (h : ∀ i j, (p:ℤ)^e ∣ M i j ↔ i ≠ j) : M.det ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  choose g w H using fun i => normalize_entry hp (mt (h i i).mp (not_not.mpr rfl))
  have hn (i j : ι) : ∃ t : ℤ, M i j = g i * t ∧
      ((t:ZMod p) = if i = j then (w i:ZMod p) else 0) := by
    by_cases hi : i = j
    · subst j
      exact ⟨w i,(H i).2.1,by simp⟩
    · obtain ⟨x,hx⟩ := (H i).2.2.2.trans ((h i j).mpr hi)
      exact ⟨p*x,by rw [hx,mul_assoc],by simp [hi]⟩
  choose t ht using hn
  let T := Matrix.of t
  let f := Int.castRingHom (ZMod p)
  have he : f.mapMatrix T = Matrix.diagonal (fun i => (w i:ZMod p)) := by
    ext i j
    rw [Matrix.diagonal_apply]
    exact (ht i j).2
  have hd : T.det ≠ 0 := by
    intro hh
    have hh' := f.map_det T
    rw [he,Matrix.det_diagonal,hh,map_zero] at hh'
    exact (prod_ne_zero_iff.mpr (fun i _ =>
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (H i).2.2.1)) hh'.symm
  have hm : M = Matrix.diagonal g * T := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact (ht i j).1
  rw [hm,det_mul,det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => (H i).1) hd

theorem separated_size (hp : p.Prime) (X Y : ι → Pt n)
    (h : ∀ i j, (p:ℤ)^e ∣ pairing (X i) (Y j) ↔ i ≠ j) : Fintype.card ι ≤ n := by
  let A := Matrix.of X
  let B := (Matrix.of Y)ᵀ
  have ht := rank_mul_eq_left_of_det_ne_zero (A*B) (1 : Matrix ι ι ℤ)
    (separated_det hp _ (e:=e) h)
  rw [one_mul,rank_one] at ht
  rw [← ht]
  exact (rank_mul_le_left A B).trans (A.rank_le_card_width.trans (Fintype.card_fin _).le)

end CY
end FourTerm

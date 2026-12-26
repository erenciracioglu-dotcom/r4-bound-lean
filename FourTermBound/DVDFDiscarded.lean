module

public import FourTermBound.DVDFRawTerms

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

variable {u v M t : ℝ}

lemma mass_pos {Ω : Type} {m : Measure Ω} {a : Ω → ℝ}
    (h : ∀ x ∈ m.atoms, 0 ≤ a x ∧ a x ≤ 1) : 0 ≤ mass m a :=
  sum_nonneg fun x hx => mul_nonneg (m.pos x hx) (h x hx).1

theorem Fits.discarded (h : Fits P B)
    (ha : ∀ x ∈ P.m.atoms, 0 ≤ a x ∧ a x ≤ 1)
    (hb : ∀ x ∈ P.n.atoms, 0 ≤ b x ∧ b x ≤ 1)
    (hm : mass P.m a ≤ 2) (hn : mass P.n b ≤ exp (-(20*B))) :
    |P.pairing a b| ≤ 5*exp (-(10*B)) := by
  have hB := h.site.large
  let A := exp (-(5*B))
  let D := exp (5*B)
  have hA : 0 ≤ A := (exp_pos _).le
  have hD : 0 ≤ D := (exp_pos _).le
  have h1 := mass_scale_le hm A hA
  have h2 := mass_scale_le hn D hD
  have ht : A*D = 1 := by unfold A D; rw [← exp_add,neg_add_cancel,exp_zero]
  have hu : A*(A*2) = 2*exp (-(10*B)) := by
    rw [← mul_assoc,mul_comm _ 2]
    unfold A
    rw [← exp_add]
    ring_nf
  have hv : D*(D*exp (-(20*B))) = exp (-(10*B)) := by
    unfold D
    rw [← exp_add,← exp_add]
    ring_nf
  have hw : D*exp (-(20*B)) ≤ exp (B^2) := by
    unfold D
    rw [← exp_add,exp_le_exp]
    nlinarith only [hB]
  have he : A*2 ≤ exp (B^2) := by
    have hA' : A ≤ 1 := exp_le_one_iff.mpr (by linarith only [hB])
    nlinarith only [hA',add_one_le_exp (B^2),hB]
  have hh := h.raw (h1.trans he) (h2.trans hw) (scaled_unit ha A hA) (scaled_unit hb D hD)
    (t:=3*exp (-(10*B))) (by
      linarith only [mul_le_mul_of_nonneg_left h1 hA,mul_le_mul_of_nonneg_left h2 hD,
        hu,hv,tiny hB,exp_pos (-(10*B))]) (by positivity)
  rw [rest_scale,ht,one_mul] at hh
  have hi := mul_le_mul hm hn (mass_pos hb) (by norm_num)
  rw [pairing]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg (mass_pos ha) (mass_pos hb))]
  linarith only [hi,hh,exp_monotone (show -(20*B) ≤ -(10*B) by linarith only [hB])]

theorem Fits.residual (h : Fits P B)
    (ha : ∀ x ∈ P.m.atoms, 0 ≤ a x ∧ a x ≤ 1)
    (hd : ∀ x ∈ P.m.atoms, 0 ≤ d x ∧ d x ≤ 1)
    (hb : ∀ x ∈ P.n.atoms, 0 ≤ b x ∧ b x ≤ 1)
    (hm : mass P.m a ≤ 2) (hm' : mass P.m d ≤ 2) (hn : mass P.n b ≤ exp (-(20*B)))
    (hc : 0 ≤ u) (hu : u ≤ 4) :
    P.pairing a b - u * P.pairing d b ≤ 25*exp (-(10*B)) := by
  obtain ⟨_,hp⟩ := abs_le.mp (h.discarded ha hb hm hn)
  obtain ⟨hq,_⟩ := abs_le.mp (h.discarded hd hb hm' hn)
  linarith only [hp,mul_le_mul_of_nonneg_left hq hc,
    mul_le_mul_of_nonneg_right hu (exp_pos (-(10*B))).le]

end Link
end DF.Tensor
end FourTerm

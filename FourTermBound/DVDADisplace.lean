module

public import FourTermBound.DVDASpine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

open scoped Pointwise

variable {α : Type} {B : Finset α} {P : α → G × G}

omit [Fintype G] in
lemma compensate (hx : x ∈ A) (hz : z ∈ 2 • A - 2 • A) : x-z ∈ 3 • A - 2 • A := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_sub.mp hz
  rw [show 3 • A = 2 • A + A from succ_nsmul A 2]
  exact Finset.mem_sub.mpr ⟨v+x,Finset.mem_add.mpr ⟨_,hv,_,hx,rfl⟩,_,hu,by abel⟩

lemma Core.shift (h : Core C f t A) (hz : z ∈ 2 • A - 2 • A) :
    exp (-3*t)*A.card ≤ ∑ y ∈ 3 • A - 2 • A, intensity C f (y+z) := by
  let U := A.image (fun a => a-z)
  have hs : U ⊆ 3 • A - 2 • A := by
    intro a ha
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    exact compensate ha' hz
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pos C f _))
  unfold U
  rw [sum_image (fun a _ b _ he => (sub_left_injective he))]
  simp only [sub_add_cancel]
  exact total_lower h.active

lemma Core.rate (h : Core C f t A) :
    exp (-31603*t) * (3 • A - 2 • A).card ≤ exp (-3*t)*A.card := by
  apply (mul_le_mul_of_nonneg_left ((h.expansion 3 2 (by decide)).trans
    (mul_le_mul_of_nonneg_left h.size (exp_pos _).le)) (exp_pos _).le).trans
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add,
    show -31603*t+600*t+31000*t = -3*t by ring]

theorem Core.displace (h : Core C f t A) (hp : ∀ w ∈ B, P w ∈ 2 • A - 2 • A) :
    ∃ y, exp (-31603*t)*B.card ≤ ∑ w ∈ B, intensity C f (y+P w) := by
  obtain ⟨x,hx⟩ := h.nonempty
  have hh : x+x ∈ A+A := Finset.mem_add.mpr ⟨x,hx,x,hx,rfl⟩
  rw [← twice] at hh
  have hn : (3 • A - 2 • A).Nonempty :=
    ⟨_,compensate hx (Finset.mem_sub.mpr ⟨_,hh,_,hh,rfl⟩)⟩
  obtain ⟨a,_,ha⟩ := exists_max_image _ (fun y => ∑ w ∈ B, intensity C f (y+P w)) hn
  have ht := sum_le_sum (s:=B) (fun w hw => h.rate.trans (h.shift (hp w hw)))
  rw [sum_comm] at ht
  have hu := ht.trans (sum_le_sum ha)
  simp only [sum_const,nsmul_eq_mul] at hu
  refine ⟨a,le_of_mul_le_mul_left ?_ (by exact_mod_cast card_pos.mpr hn :
    0 < ((3 • A - 2 • A).card:ℝ))⟩
  exact le_trans (le_of_eq (by ring)) hu

end DG.Derivatives
end FourTerm

module

public import FourTermBound.DVOrbitStep

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open FourTerm.Dyadic
variable {α : Type} {S : Finset α} {ε w : ℝ}

lemma bucket (h : S.Nonempty) (f : α → Vec d) (hε : 0 < ε)
    (hf : ∀ x ∈ S, ∀ i, Dyadic.Unit (f x i)) :
    ∃ a ∈ S, ∃ T ⊆ S, T.Nonempty ∧ S.card ≤ bins ε ^ d * T.card ∧
      ∀ x ∈ T, Bounded (f x-f a) ε := by
  let key (x : α) := fun i => bin ε (f x i)
  have sub : S.image key ⊆ labels (bins ε) d := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [labels,Fintype.mem_piFinset]
    exact fun i => mem_range.mpr (bin_lt hε (hf x hx i))
  obtain ⟨a,ha,hc⟩ := largest_fiber h key
  refine ⟨a,ha,S.filter (fun x => key x = key a),filter_subset _ _,⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩,
    hc.trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans (labels_size _ _).le)),?_⟩
  intro x hx i
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  exact bin_close hε (hf _ hx _) (hf _ ha _) (congrFun hx' i)

lemma bucket_cost (hw : 100 ≤ w) (he : ε = exp (-(20*w))) :
    ((bins ε ^ d:ℕ):ℝ) ≤ exp (d*(21*w)) := by
  subst ε
  rw [Nat.cast_pow,exp_nat_mul]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  apply (bins_upper (exp_pos _)
    (exp_le_one_iff.mpr (by linarith only [hw]))).trans
  rw [div_le_iff₀ (exp_pos _),← exp_add]
  linarith only [hw,add_one_le_exp (21*w+-(20*w))]

lemma increments (g : Orbit n d k) (s t : Pt n) :
    increment g (s-t) = increment g s - increment g t := by
  unfold increment
  have h := increment_eq g (s-t) t
  rw [add_sub_cancel] at h
  unfold increment at h
  rw [h]
  abel

theorem horizontal_cell (g : Orbit n d k) (hne : S.Nonempty) (D : α → Pt n) (hw : 100 ≤ w) :
    ∃ a ∈ S, ∃ T ⊆ S, T.Nonempty ∧ (S.card:ℝ) ≤ exp (d*(21*w)) * T.card ∧
      ∃ p : α → Pt d, ∀ x ∈ T, Bounded (rem g (D x - D a) (p x)) (exp (-(20*w))) := by
  let f (x : α) := fun i => Int.fract (increment g (D x) i)
  obtain ⟨a,ha,T,hT,ht,hc,hf⟩ := bucket hne f (exp_pos (-(20*w)))
    (fun _ _ _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
  refine ⟨a,ha,T,hT,ht,?_,fun x i => ⌊increment g (D x) i⌋ - ⌊increment g (D a) i⌋,?_⟩
  · apply le_trans (Nat.cast_le.mpr hc)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (bucket_cost hw rfl) (Nat.cast_nonneg _)
  · intro x hx i
    rw [rem,increments,Pi.sub_apply,Pi.sub_apply,asReal,Int.cast_sub]
    convert hf x hx i using 2
    simp only [f,Pi.sub_apply,Int.fract]
    ring

end DJ
end FourTerm

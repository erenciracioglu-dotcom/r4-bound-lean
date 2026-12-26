module

public import FourTermBound.DVDFProductMass
public import FourTermBound.DVDFSingleton

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ : Type} [DecidableEq β] {s t : Finset β} {i j : β}
  {μ : β → Measure α} {ν : β → Measure δ} {K : β → δ → Measure α}
  {f : (β → α) → ℝ} {g : (β → δ) → ℝ} {c : ℝ} {z : β → α} {y : β → δ}

def Contracts (m : Measure α) (n : Measure δ) (K : δ → Measure α) (c : ℝ) :=
  ∀ f : α → ℝ, mass m f = 0 →
    mass n (fun y => mass (K y) f ^ 2) ≤ c^2 * mass m (fun x => f x ^ 2)

def mix (K : β → δ → Measure α) (s : Finset β) (f : (β → α) → ℝ)
    (z : β → α) (y : β → δ) :=
  total (fun i => K i (y i)) s f z

lemma total_agree {μ μ' : β → Measure α} (he : ∀ j ∈ s, μ j = μ' j) :
    total μ s f = total μ' s f := by
  induction s using Finset.induction_on with
  | empty => rw [empty,empty]
  | @insert i s hi ih =>
    rw [outer _ hi,outer _ hi,ih (fun j hj => he j (mem_insert_of_mem hj))]
    ext z
    simp only [one,he i (mem_insert_self _ _)]

lemma free_step (μ μ' : β → Measure α) (hne : i ≠ j) (f : (β → α) → ℝ) :
    one μ i (one μ' j f) = one μ' j (one μ i f) := by
  ext z
  simp only [one,mul_sum,update_comm hne]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

lemma shift_free (hi : i ∉ s) (μ μ' : β → Measure α) (f : (β → α) → ℝ) :
    one μ i (total μ' s f) = total μ' s (one μ i f) := by
  induction s using Finset.induction_on with
  | empty => rw [empty,empty]
  | @insert j s hj ih =>
    simp only [mem_insert,not_or] at hi
    rw [outer _ hj,outer _ hj,free_step μ μ' hi.1,ih hi.2]

lemma mix_step (hi : i ∉ s) (K : β → δ → Measure α) (f : (β → α) → ℝ)
    (z : β → α) (y : β → δ) (b : δ) :
    mix K (insert i s) f z (update y i b) =
      mass (K i b) (fun a => mix K s f (update z i a) y) := by
  have he j (hj : j ∈ s) : K j (update y i b j) = K j (y j) := by
    rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  unfold mix
  rw [outer _ hi,total_agree he]
  simp only [one,update_self,mass]

lemma mix_center (hi : i ∉ s) (h : one μ i f = fun _ => 0) (K : β → δ → Measure α)
    (z : β → α) (y : β → δ) :
    mass (μ i) (fun a => mix K s f (update z i a) y) = 0 := by
  change one μ i (total (fun j => K j (y j)) s f) z = 0
  rw [shift_free hi,h,zero_total]

end DF.Tensor
end FourTerm

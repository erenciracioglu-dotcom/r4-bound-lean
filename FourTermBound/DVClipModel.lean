module

public import FourTermBound.DVClipIteration

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
variable {α : Type} {s : Finset α} {M θ : ℝ} {f a : α → ℝ}

variable {Good Atom : (α → ℝ) → Prop} {n k : ℕ}

/-- A real model with equally weighted, oriented atoms. The tail is
estimated on the ambient box, precisely where later domination is used. -/
structure Model (s : Finset α) (M θ : ℝ) (Atom Good : (α → ℝ) → Prop) (f : α → ℝ) where
  n : ℕ
  g : Fin n → α → ℝ
  H : α → ℝ
  R : α → ℝ
  count : (n:ℝ) ≤ 1 / θ^2
  atoms : ∀ i, Atom (g i)
  bounded : ∀ i, ∀ x ∈ s, |g i x| ≤ 1
  spec : ∀ x, f x = sumAt θ g x + H x + R x
  small : Good H
  trunc : ∀ x, |H x| ≤ M
  error : avg s (fun x => |R x|) ≤ 1/(2*M)

lemma Model.price {D : Model s M θ Atom Good f} (ht : 0 < θ) :
    (D.n:ℝ)*θ ≤ 1/θ := by
  apply (mul_le_mul_of_nonneg_right D.count ht.le).trans_eq
  field_simp

lemma Model.range (D : Model s M θ Atom Good f) (ht : 0 < θ)
    (hf : ∀ x ∈ s, |f x| ≤ 1) (x : α) (hx : x ∈ s) :
    |D.R x| ≤ 1 + 1/θ + M := by
  have he : D.R x = f x - sumAt θ D.g x - D.H x := by linarith only [D.spec x]
  rw [he]
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_sub _ _).trans (add_le_add (hf x hx) ?_)) (D.trunc x)
  exact (sum_le ht.le D.g (fun i => D.bounded i x hx)).trans (Model.price (D:=D) ht)

theorem decompose (hs : s.Nonempty) (hm : 0 < M) (ht : 0 < θ)
    (hd : Detects s M θ Atom Good) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    Nonempty (Model s M θ Atom Good f) := by
  let k := ⌊1 / θ^2⌋₊ + 1
  have hk : 1 < (k:ℝ)*θ^2 := by
    rw [← div_lt_iff₀ (by positivity : 0 < θ^2)]
    simpa only [k,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (1 / θ^2)
  obtain ⟨n,g,hn,ha,hg,hr⟩ := iterate hs hm.le ht.le hd ((risk_bound hs hf).trans_lt hk)
  let H := fun x => clip M (f x - sumAt θ g x)
  refine ⟨⟨n,g,H,fun x => f x - sumAt θ g x - H x,?_,fun i => (ha i).1,fun i => (ha i).2,
    fun x => by ring,hg,fun x => clip_bound hm.le _,tail hm (hr.trans (risk_bound hs hf))⟩⟩
  exact (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_lt_succ hn)).trans (Nat.floor_le (by positivity))

end DP
end FourTerm

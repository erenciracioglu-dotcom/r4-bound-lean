module

public import FourTermBound.DVHatInterval

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Hat
open Cubes.Count
variable {M j q : ℕ} {x y a b h r : ℝ} {k : ℤ}

abbrev Label (q : ℕ) := ZMod q × ℤ


def labels (M q : ℕ) [NeZero q] := (univ : Finset (ZMod q)) ×ˢ band (M+1)

lemma label_count (M q : ℕ) [NeZero q] :
    (labels M q).card = q*(2*(M+1)+1) := by
  rw [labels,card_product,card_univ,ZMod.card,band_size]

def basis (M : ℕ) (r : ZMod q) (x : ℝ) (e : Label q) :=
  if r = e.1 then line e.2 (scale M x) else 0

lemma positive (M : ℕ) (r : ZMod q) (x : ℝ) (e : Label q) :
    0 ≤ basis M r x e := by unfold basis; split; exact nn _ _; exact le_rfl

lemma bounded (M : ℕ) (r : ZMod q) (x : ℝ) (e : Label q) :
    basis M r x e ≤ 1 := by unfold basis; split; exact cap _ _; exact zero_le_one

lemma total [NeZero q] (M : ℕ) (r : ZMod q) (x : ℝ) :
    ∑ e ∈ labels M q, basis M r x e = ∑ k ∈ band (M+1), line k (scale M x) := by
  rw [labels,sum_product,sum_comm]
  simp [basis]

lemma supported [NeZero q] {e : Label q} {r : ZMod q} (hM : 2 ≤ M) (he : e ∈ labels M q)
    (h : basis M r x e ≠ 0) : |x| ≤ 1 := by
  apply support hM (mem_product.mp he).2
  intro hx
  exact h (by simp [basis,hx])

lemma match_basis {e : Label q} {s t : ZMod q} (hM : 0 < M)
    (hx : basis M s x e ≠ 0) (hy : basis M t y e ≠ 0) :
    s = t ∧ |x-y| ≤ 1/M := by
  unfold basis at hx hy
  split at hx <;> try contradiction
  split at hy <;> try contradiction
  exact ⟨by solve_by_elim [Eq.trans,Eq.symm],near hM hx hy⟩

lemma vary (M : ℕ) (s : ZMod q) (x y : ℝ) (e : Label q) :
    |basis M s x e-basis M s y e| ≤ 2*M*|x-y| := by
  unfold basis
  split
  · exact (lip _ _ _).trans_eq (doubled M x y)
  rw [sub_self,abs_zero]
  positivity

end Cubes.Hat
end FourTerm

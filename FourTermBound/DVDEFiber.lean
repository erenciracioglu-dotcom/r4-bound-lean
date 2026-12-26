module

public import FourTermBound.DVDEWindow
public import FourTermBound.DVDISlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}


def fiber (I : Box) (Q : ℕ) (p : Pt I.n) := I.sites.filter (fun x => Matches Q x p)

lemma mem_fiber {z : Pt I.n} : z ∈ fiber I Q p ↔ z ∈ cell I Q p := mem_filter

lemma refine_fiber (hp : Matches D p o) :
    (fiber I D o).filter (fun z => rems (D*q) z = rems (D*q) p) = fiber I (D*q) p := by
  ext z
  rw [mem_filter,mem_fiber,mem_fiber,← matches_iff]
  exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,fun hz => ⟨cell_subset hp hz,hz.2⟩⟩

def extra (V : Progressions n) : Progressions n :=
  {V with len := fun i => V.len i+1, nonempty := fun _ => Nat.succ_pos _}

lemma Child.contains (hv : Child I D o q V) (ha : Matches V.step V.base p) :
    V.support ⊆ fiber I V.step p := by
  intro z hz
  have hh := hv.inside z hz
  exact mem_fiber.mpr ⟨hh.1,hh.2.trans ha⟩

lemma Child.covers (hv : Child I D o q V) (ha : Matches V.step V.base p) :
    fiber I V.step p ⊆ (extra V).support := by
  intro z hz
  have hh := mem_fiber.mp hz
  have hm := hh.2.trans ha.symm
  rw [(extra V).mem_support]
  intro i
  obtain ⟨v,hv'⟩ := hm i
  have ht := (I.mem _).mp hh.1 i
  have hb := hv.base i
  have hp := V.positive
  have h₁ : 0 ≤ v := by
    by_contra! hn
    have he := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) (Int.natCast_nonneg V.step)
    rw [mul_neg_one] at he
    omega
  have h₂ : v < (V.len i:ℤ)+1 := by
    by_contra! hn
    have he := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg V.step)
    have hx : I.H i < V.step*(V.len i+1) := by
      have ht' := Nat.mod_lt (I.H i) hp
      have he' := Nat.mod_add_div (I.H i) V.step
      rw [hv.lengths,mul_add,mul_one]
      omega
    have hy : (I.H i:ℤ) < V.step*((V.len i:ℤ)+1) := by exact_mod_cast hx
    omega
  refine mem_image.mpr ⟨v,mem_Ico.mpr ⟨h₁,?_⟩,?_⟩
  · simpa [extra] using h₂
  · change V.base i + V.step*v = z i
    omega

lemma Setting.child (h : Setting I b) (hQ : 0 < D*q)
    (hh : ((D*q:ℕ):ℝ) ≤ exp (b^34)) (hp : Matches D p o) :
    ∃ V, Child I D o q V ∧ Matches V.step V.base p := by
  have hs (i : Fin I.n) : D*q ≤ I.H i := by
    have he : 1 ≤ exp (20*b^21) := one_le_exp_iff.mpr (by have := h.base; positivity)
    have ht := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (D*q))).trans (h.ratio hh i)
    rw [mul_one] at ht
    exact_mod_cast ht
  have ha := DQ.match_rems (D*q) p
  let V : Progressions I.n := ⟨D*q,hQ,rems (D*q) p,fun i => I.H i/(D*q),
    fun i => Nat.div_pos (hs i) hQ⟩
  refine ⟨V,⟨rfl,?_,(ha.mod (dvd_mul_right _ _)).trans hp,fun _ => rfl⟩,ha⟩
  have h₀ : 0 < ((D*q:ℕ):ℤ) := by exact_mod_cast hQ
  exact fun _ => ⟨Int.emod_nonneg _ h₀.ne',Int.emod_lt_of_pos _ h₀⟩

end Branch

end DE
end FourTerm

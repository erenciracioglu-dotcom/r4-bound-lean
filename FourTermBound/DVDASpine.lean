module

public import FourTermBound.DVDACore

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

variable {U S : Finset (G × G)} {k : ℕ}

structure Core (C : Pairing G) (f : G → ℂ) (t : ℝ) (A : Finset (G × G)) : Prop where
  large : 100 ≤ t
  active : A ⊆ level C f (exp (-3*t))
  size : (Fintype.card G:ℝ) ≤ exp (31000*t) * A.card
  vertical_free : vertical A = ∅
  double : ((A+A).card:ℝ) ≤ exp (600*t)*Fintype.card G
  expansion : ∀ m n : ℕ, m+n ≤ 10 →
    ((m • A - n • A).card:ℝ) ≤ exp (600*t)*Fintype.card G

omit [Fintype G] in
lemma mono_mix (h : U ⊆ A) (m n : ℕ) : m • U - n • U ⊆ m • A - n • A := by
  intro w hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hw
  exact Finset.mem_sub.mpr ⟨x,mono_sum h m hx,y,mono_sum h n hy,rfl⟩

theorem core (hf : ∀ x, ‖f x‖ ≤ 1) (ht : 100 ≤ t) (hc : exp (-t) ≤ C.cube f) :
    ∃ A : Finset (G × G), Core C f t A := by
  obtain ⟨A,hA⟩ := network hf (exp_pos _) (small_threshold ht) hc
  have hr := lower_threshold ht
  obtain ⟨U,hs,_,hu,hv⟩ := hA.projection hf ht hr
  refine ⟨U,ht,fun x hx => mem.mpr (hr.trans (mem.mp (hA.active (hs hx)))),hu,hv,?_,?_⟩
  · rw [← twice]
    exact (Nat.cast_le.mpr (card_le_card (mono_sum hs 2))).trans
      ((hA.sums 2).trans (hA.rate hf ht hr (by decide)))
  intro m n hm
  exact (Nat.cast_le.mpr (card_le_card (mono_mix hs m n))).trans
    ((hA.mixed m n).trans (hA.rate hf ht hr hm))

lemma Core.nonempty (h : Core C f t A) : A.Nonempty := by
  by_contra hh
  have he := h.size
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,mul_zero] at he
  exact (not_le_of_gt (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card G)) he

end DG.Derivatives
end FourTerm

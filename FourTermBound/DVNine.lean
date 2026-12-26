module

public import FourTermBound.DVPerpendicular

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

variable {r : ℕ}

def weighted {t : ℕ} (a x : Pt t) := ∑ i, x i ^ 2 * a i

def Nine : Prop := ∀ p e, Nat.Prime p → ∀ a : Pt 9,
  ∃ x, ¬ Matches p x 0 ∧ ((p^e:ℕ):ℤ) ∣ weighted a x

lemma prev_space (r : ℕ) (hr : 0 < r) :
    8*r^2 + 9 + 8*(r+1+1) ≤ 8*(r+1)^2 + 9 := by
  nlinarith

theorem Nine.common (h : Nine) : CommonZeros := by
  intro r p e hr hp
  by_cases he : e = 0
  · subst e
    intro m hm F
    obtain ⟨x,hx,_,_⟩ := unrestricted hp 0 (m:=m)
      (by nlinarith [Nat.mul_le_mul hr hr]) (Fin 0) Fin.elim0 (by simp)
    exact ⟨x,hx,fun _ => by simp⟩
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    obtain _ | r := r
    · contradiction
    intro m hm F
    let G := fun i : Fin r => F i.succ
    let P := fun x : Pt m => ∀ i, ((p^e:ℕ):ℤ) ∣ value (G i) x
    have hP : FindWithin m p e (8*(r+1+1)) P := by
      by_cases h₀ : r = 0
      · subst r
        intro ι hι L hL
        obtain ⟨x,hx,hl,_⟩ := unrestricted hp e (m:=m) hm ι L hL
        exact ⟨x,hx,hl,fun i => Fin.elim0 i⟩
      · intro ι hι L hL
        exact (ih r (by omega) (by omega)).constrained hp L
          (le_trans (Nat.add_le_add_left hL _) ((prev_space r (by omega)).trans hm)) G
    obtain ⟨V,hV,ht,ho⟩ := perpendicular hp (Nat.pos_of_ne_zero he) F hP 9 le_rfl
    obtain ⟨c,hc,hz⟩ := h p e hp (fun i => value (F 0) (V i))
    refine ⟨combine V c,fun h' => hc (hV _ h'),fun l => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) l
    · have hh := dvd_add (value_orthogonal (F 0) V (ho 0) c) hz
      unfold weighted at hh
      rwa [sub_add_cancel] at hh
    · exact value_zero_span _ _ (fun j => ht j i) (ho _) _

end CY
end FourTerm

module

public import FourTermBound.DVTwoProjections

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {m : ℕ} {D : DJ.Expansion F (b^2)}

variable {ok : (β → Pair d k) → Prop}


def stationary (H : AddSubgroup (Vec k)) (s : Finset β) (F : Test d k)
    (r : ℝ) (hr : exp (-(b^5)) ≤ r) (hb : 100 ≤ b) (g : β → Pair d k) :
    Inserted F H s r 0 where
  cost := 2*b^5
  large := by linarith only [hb,le_self_pow₀ (show 1 ≤ b by linarith only [hb]) (by decide : (5:ℕ) ≠ 0)]
  room := by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact hr
  size := by rw [Nat.cast_zero]; have hp : 0 ≤ b := by linarith only [hb]
             positivity
  formula i _ := g i
  period _ _ _ _ := rfl
  motion _ _ _ _ _ he _ := by rw [sub_self,abs_zero]; exact mul_nonneg (exp_pos _).le he

lemma direct (hf : Data F b) (hr : exp (-(b^5)) ≤ r) (hb : 100 ≤ b)
    (ho : ok (fun i => (X i,Z i))) :
    Contact b r F s a X Z ok := by
  let D := decomposition hb hf
  let H := hidden D s a X Z
  refine ⟨D,0,stationary H s F r hr hb (fun i => (X i,Z i)),0,0,
    fun _ _ => same F H _,fun _ _ _ _ => rfl,?_⟩
  exact fun _ _ => ⟨_,ho,fun _ _ => same F H _⟩

lemma Contact.enlarge {ok' : (β → Pair d k) → Prop} (h : Contact b r F s a X Z ok)
    (h' : ∀ g, ok g → ok' g) : Contact b r F s a X Z ok' := by
  obtain ⟨D,m,T,θ,φ,hT,hm,ho⟩ := h
  refine ⟨D,m,T,θ,φ,hT,hm,fun x hx => ?_⟩
  obtain ⟨g,hg,he⟩ := ho x hx
  exact ⟨g,h' g hg,he⟩

end Signal
end FourTerm

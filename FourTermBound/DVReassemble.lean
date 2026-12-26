module

public import FourTermBound.DVInsertFamily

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

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

variable {B : ℝ} {θ φ l u v : β → Vec m} {ok : (β → Pair d k) → Prop}

namespace Coordinates
variable (W : Coordinates F H s b B r m)

/-- A bounded constant suffices even though the recovered kernel
shift from the second averaging can be arbitrarily large. -/
lemma outputs (he : ∀ i ∈ s, φ i = l i + u i + v i)
    (ho : ∀ c : Vec m, Bounded c 1 → ok (W.reassemble l u v c)) :
    W.test.outputs a θ φ ok := by
  intro c _
  obtain ⟨p,hp⟩ := floor_reduce c
  refine ⟨_,ho _ hp,fun i hi => ?_⟩
  apply (W.reduce i hi (φ i+c) p).symm.trans
  rw [add_assoc,he i hi]
  exact W.assemble _ hi _ _ _ _

variable {D : DJ.Expansion F (b^2)}

theorem contact (W : Coordinates F (hidden D s a X Z) s b B r m)
    (ht : ∀ i ∈ s, equivalent F (hidden D s a X Z) (X i,Z i) (W.test.formula i (θ i)))
    (hm : W.test.matched a θ φ)
    (he : ∀ i ∈ s, φ i = l i + u i + v i)
    (ho : ∀ c : Vec m, Bounded c 1 → ok (W.reassemble l u v c)) :
    Contact b r F s a X Z ok := ⟨D,m,W.test,θ,φ,ht,hm,W.outputs he ho⟩

theorem transfer (W : Coordinates F (hidden D s a X Z) s b B r m)
    (ht : ∀ i ∈ s, equivalent F (hidden D s a X Z) (X i,Z i) (W.test.formula i (θ i)))
    (hm : W.test.matched a θ φ)
    (he : ∀ i ∈ s, φ i = l i + u i + v i)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hr : exp (-(b^5)) ≤ r) (hu : r ≤ avg s fun i => a i * F.F (X i) (Z i)) :
    ∃ c : Vec m, Bounded c 1 ∧ ∃ w : Vec k, Bounded w 1 ∧
      98*r/100 < avg s fun i => a i * F.F (W.reassemble l u v c i).1
        ((W.reassemble l u v c i).2+w) := by
  let P (g : β → Pair d k) := ∃ c, Bounded c 1 ∧ g = W.reassemble l u v c
  have hc := W.contact ht hm he (ok:=P) (fun c hc => ⟨c,hc,rfl⟩)
  obtain ⟨_,⟨c,hc,rfl⟩,w,hw,hf⟩ := hc.transfer W.big hs ha hr hu
  exact ⟨c,hc,w,hw,hf⟩

end Coordinates

end Signal
end FourTerm

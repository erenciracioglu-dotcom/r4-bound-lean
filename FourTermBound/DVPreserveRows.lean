module

public import FourTermBound.DVSignalRows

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

variable (D : DJ.Expansion F b)

lemma preserve (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hδ : 0 ≤ δ) (w : β → Vec k)
    (hw : ∀ i ∈ s, w i ∈ nullspace (active D s a X Z δ))
    (hr : r < (avg s fun i => a i * F.F (X i) (Z i)) -
      (2 * exp (-(b^4)) + D.rows.card*(2*δ))) :
    ∃ x ∈ nullspace (active D s a X Z δ),
      r < avg s fun i => a i * F.F (X i) (Z i + (x + w i)) := by
  let H := nullspace (active D s a X Z δ)
  let v : β → H := fun i => if hi : i ∈ s then ⟨w i,hw i hi⟩ else 0
  have he (i) (hi : i ∈ s) : (v i:Vec k) = w i := by simp [v,hi]
  obtain ⟨x,hx⟩ := change hs (expansion D ha X Z H) hδ
    (fun j => by simp [rowValue])
    (fun _ _ => (wave.norm _).le)
    (fun j hj x => by rw [show rowValue j (x:Vec k) = 0 from x.property j hj,wave.zero])
    (fun i hi x => effect_cap ha F X Z i hi x)
    (r:=r) (by simpa only [effect,AddSubgroup.coe_zero,add_zero] using hr) v
  refine ⟨x,x.property,hx.trans_eq (avg.congr ?_)⟩
  intro i hi
  change a i * F.F (X i) (Z i + ((x:Vec k) + (v i:Vec k))) = _
  rw [he i hi]

def equivalent (F : Test d k) (H : AddSubgroup (Vec k))
    (x z : Vec d × Vec k) : Prop :=
  ∃ v ∈ H, ∀ r, F.F x.1 (x.2+(r+v)) = F.F z.1 (z.2+r)

theorem restore (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hδ : 0 ≤ δ) (g : β → Vec d × Vec k)
    (hg : ∀ i ∈ s, equivalent F (nullspace (active D s a X Z δ)) (X i,Z i) (g i))
    (hr : r < (avg s fun i => a i * F.F (X i) (Z i)) -
      (2 * exp (-(b^4)) + D.rows.card*(2*δ))) :
    ∃ x ∈ nullspace (active D s a X Z δ),
      r < avg s fun i => a i * F.F (g i).1 ((g i).2+x) := by
  unfold equivalent at hg
  choose! v hv he using hg
  obtain ⟨x,hx,hu⟩ := preserve D hs ha hδ v hv hr
  refine ⟨x,hx,hu.trans_eq (avg.congr ?_)⟩
  intro i hi
  exact congrArg (fun y => a i * y) (he i hi x)

end Signal
end FourTerm

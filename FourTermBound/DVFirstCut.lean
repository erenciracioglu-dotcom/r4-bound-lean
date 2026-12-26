module

public import FourTermBound.DVMixed
public import FourTermBound.DVHorizontal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Joint
variable {m d k : ℕ} {I J : Box} {ε : ℝ}

def spatial {n : ℕ} (G : Joint n m d k) (i : Fin d) : Pt n →+ ℝ :=
  Affine.linear _ (G.horiz i)

lemma int_pull {n : ℕ} (b : Pt n →+ Pt d) (i : Fin d) :
    Affine (fun v => asReal (-b v) i) := by
  simp only [asReal,Pi.neg_apply,Int.cast_neg]
  exact (Affine.intCoord b i).neg

/-- Right reduction in the horizontal coordinates. The old central translation w
is left untouched, so no mixed terms involving the lift integers are introduced. -/
theorem first (G : Joint I.n m d k) (F : Test d k) {j : Cut J I} {b : Pt J.n →+ Pt d}
    (h : LinearCut I (spatial G) ε J j b) :
    ∃ R : Joint J.n m d k,
      (∀ x ∈ J.sites, Bounded (R.X x) ε) ∧
      (∀ u T, Bounded (asReal u) T → Bounded (R.Y u) (1+m*T)) ∧
      ∀ x u w, G.atXY F (j.atPt x) u w = R.atXY F x u w := by
  have hr (i : Fin d) := ((Affine.const (G.X j.base i)).add (G.horiz' i)).reduce
  choose K hK hL using hr
  let a : Pt J.n → Pt d := fun x => -b x
  let l : Pt m → Pt d := fun u i => -K i u
  let P : Pt J.n → Vec d := fun x => G.X (j.atPt x)
  let X : Pt J.n → Vec d := fun x => P x - G.X j.base + asReal (a x)
  let Y : Pt m → Vec d := fun u => G.X j.base + G.Y u + asReal (l u)
  let Z : Pt J.n → Pt m → Vec k :=
    fun x u => G.Z (j.atPt x) u + F.G.cross (P x + G.Y u) (asReal (a x) + asReal (l u))
  have hp (i : Fin d) : Affine (fun x => P x i) := (G.horiz i).pull j
  have ha (i : Fin d) : Affine (fun x => asReal (a x) i) := int_pull b i
  have hl (i : Fin d) : Affine (fun u => asReal (l u) i) := by
    simp only [asReal,l,Int.cast_neg]
    exact (hK i).neg
  have hx (i : Fin d) : Affine (fun x => X x i) :=
    ((hp i).sub (.const _)).add (ha i)
  have hy (i : Fin d) : Affine (fun u => Y u i) :=
    ((Affine.const _).add (G.horiz' i)).add (hl i)
  have hz (i : Fin k) : Mixed (fun x u => Z x u i) :=
    ((G.central i).pull j).add (Mixed.bilinear F.G hp ha G.horiz' hl i)
  refine ⟨⟨X,Y,Z,hx,hy,hz⟩,?_,?_,?_⟩
  · intro x hu i
    change |X x i| ≤ ε
    have e := (G.horiz i).on_shift j x
    simp only [X,P,a,asReal,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Int.cast_neg]
    change G.X (j.atPt x) i - G.X j.base i = spatial G i (j.lin x) at e
    rw [e,← sub_eq_add_neg]
    exact h.approximates _ hu _
  · intro u T hu i
    change |Y u i| ≤ _
    simp only [Y,l,asReal,Pi.add_apply,Int.cast_neg,← sub_eq_add_neg]
    exact hL i u T hu
  · intro x u w
    have e : asReal (a x + l u) = asReal (a x) + asReal (l u) := by
      funext i
      simp [asReal]
    have e₁ : P x + G.Y u + asReal (a x + l u) = X x + Y u := by
      rw [e]
      funext i
      simp only [X,Y,Pi.add_apply,Pi.sub_apply]
      ring
    have e₂ : G.Z (j.atPt x) u + w + asReal (0:Pt k) +
        F.G.cross (P x+G.Y u) (asReal (a x + l u)) = Z x u + w := by
      rw [e,asReal_zero,add_zero,add_right_comm]
    change F.F (P x + G.Y u) (G.Z (j.atPt x) u + w) = F.F (X x+Y u) (Z x u+w)
    rw [← F.invariant _ _ (a x + l u) 0,e₁,e₂]

end Joint
end FourTerm

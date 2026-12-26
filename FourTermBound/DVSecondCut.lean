module

public import FourTermBound.DVFirstCut

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
variable {n m d k : ℕ} {I J : Box} {ε T B : ℝ}

structure Expansion (n m k : ℕ) where
  P : Fin k → Pt n → ℝ
  Q : Fin k → Pt m → ℝ
  A : Fin k → Fin m → Pt n → ℝ
  left : ∀ i, Quadratic (P i)
  right : ∀ i, Quadratic (Q i)
  aff : ∀ i j, Affine (A i j)

def Expansion.eval (W : Expansion n m k) (x : Pt n) (u : Pt m) : Vec k :=
  fun i => W.P i x + W.Q i u + ∑ j, W.A i j x * u j

lemma Joint.expand (G : Joint n m d k) : ∃ W : Expansion n m k, ∀ x u, G.Z x u = W.eval x u := by
  have h := G.central
  unfold Mixed at h
  choose P Q A hp hq ha he using h
  exact ⟨⟨P,Q,A,hp,hq,ha⟩,fun x u => funext fun i => he i x u⟩

namespace Expansion

def rows (W : Expansion n m k) (p : Fin (k*m)) : Pt n →+ ℝ :=
  let i : Fin k × Fin m := finProdFinEquiv.symm p
  Affine.linear _ (W.aff i.1 i.2)

def pure (W : Expansion n m k) (x : Pt n) (u : Pt m) : Vec k :=
  fun i => W.Q i u + ∑ j, W.A i j x * u j

lemma pure_quad (W : Expansion n m k) (x : Pt n) (i : Fin k) :
    Quadratic (fun u => W.pure x u i) := by
  have a : Affine (fun u : Pt m => ∑ j, W.A i j x * u j) :=
    ⟨0,fun j => W.A i j x,by funext; simp [form]⟩
  exact (W.right i).add a.quadratic

def integerPart {n : ℕ} (b : Pt n →+ Pt (k*m)) (x : Pt n) (u : Pt m) : Pt k :=
  fun i => ∑ j, b x (finProdFinEquiv (i,j)) * u j

variable (W : Expansion I.n m k) {j : Cut J I} {b : Pt J.n →+ Pt (k*m)}

lemma entry (h : LinearCut I W.rows ε J j b) (x : Pt J.n) (hx : x ∈ J.sites)
    (i : Fin k) (l : Fin m) :
    |W.A i l (j.atPt x) - W.A i l j.base - b x (finProdFinEquiv (i,l))| ≤ ε := by
  rw [(W.aff i l).on_shift j x]
  simpa only [rows,Equiv.symm_apply_apply] using h.approximates _ hx (finProdFinEquiv (i,l))

theorem residual (h : LinearCut I W.rows ε J j b) (he : 0 ≤ ε) (x : Pt J.n)
    (hx : x ∈ J.sites) (u : Pt m) (hu : Bounded (asReal u) T) (w : Vec k) :
    Bounded ((W.eval (j.atPt x) u + w - asReal (integerPart b x u)) -
      (W.pure j.base u + ((fun i => W.P i (j.atPt x)) + w))) (m*(ε*T)) := by
  intro i
  have eq : ((W.eval (j.atPt x) u + w - asReal (integerPart b x u)) -
      (W.pure j.base u + ((fun i => W.P i (j.atPt x)) + w))) i =
      ∑ l, (W.A i l (j.atPt x) - W.A i l j.base - b x (finProdFinEquiv (i,l))) * u l := by
    simp only [Pi.sub_apply,Pi.add_apply,eval,pure,asReal,integerPart,Int.cast_sum,Int.cast_mul,
      sub_mul,sum_sub_distrib]
    ring
  rw [eq]
  apply sum_bound
  intro l
  rw [abs_mul]
  exact mul_le_mul (W.entry h x hx i l) (hu l) (abs_nonneg _) he

end Expansion

def testLoss (d m : ℕ) (B T ε : ℝ) :=
  horizontalCost d B (1+m*T) ε + exp B * (m*(ε*T))

lemma Test.erase (F : Test d k) (x : Vec d) (z : Vec k) (b : Pt k) :
    F.F x z = F.F x (z-asReal b) := by
  apply F.periodic
  exact fun i => ⟨b i, by simp [asReal]⟩

theorem Joint.second (G : Joint I.n m d k) {F : Test d k} (hF : Data F B)
    (he : 0 ≤ ε) (ht : 0 ≤ T)
    (hx : ∀ x ∈ I.sites, Bounded (G.X x) ε)
    (hy : ∀ u T, Bounded (asReal u) T → Bounded (G.Y u) (1+m*T))
    {W : Expansion I.n m k} (hw : ∀ x u, G.Z x u = W.eval x u)
    {j : Cut J I} {b : Pt J.n →+ Pt (k*m)} (h : LinearCut I W.rows ε J j b) :
    ∃ (R : Orbit m d k) (P : Fin k → Quad J.n), ∀ x ∈ J.sites, ∀ u, Bounded (asReal u) T →
      ∀ w, |G.atXY F (j.atPt x) u w - R.translate F u (value P x + w)| ≤ testLoss d m B T ε := by
  let R : Orbit m d k := ⟨G.Y,W.pure j.base,G.horiz',W.pure_quad _⟩
  let P : Fin k → Quad J.n := fun i => ((W.left i).pull j).choose
  have e (x) : value P x = (fun i => W.P i (j.atPt x)) :=
    funext fun i => ((W.left i).pull j).choose_spec x
  refine ⟨R,P,?_⟩
  intro x hx' u hu w
  have ha : Bounded (G.Y u - (G.X (j.atPt x) + G.Y u)) ε := by
    intro i
    simpa [Cut.atPt] using hx _ (j.into x hx') i
  have h₁ := hF.horizontal _ _ (W.eval (j.atPt x) u+w) (by positivity) he (hy u T hu) ha
  have h₂ := W.residual h he x hx' u hu w
  rw [atXY,hw]
  change |_ - F.F (G.Y u) (W.pure j.base u + (value P x+w))| ≤ _
  rw [e]
  apply (abs_sub_le _ (F.F (G.Y u) (W.eval (j.atPt x) u+w)) _).trans
  apply add_le_add _ _
  · rw [abs_sub_comm]; exact h₁
  · rw [F.erase _ _ (Expansion.integerPart b x u)]
    exact hF.vertical (G.Y u) _ _ _ (by positivity) h₂

end FourTerm

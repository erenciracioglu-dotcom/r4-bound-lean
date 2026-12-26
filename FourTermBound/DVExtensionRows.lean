module

public import FourTermBound.DVReader

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
variable {q : ℕ} {r : ℝ} {τ : Pt I.n → ℂ}


def Reader.extendsAt (q : ℕ) (A : Chart p w U) (x : Pt I.n) (k : Pt d) (i : Pt I.n) :=
  (∀ l, (x l:ZMod q) = i l) ∧ (∀ l, (k l:ZMod q) = height A i l)

namespace Reader
variable {g : Pt I.n → ℝ}

def ofSites (q : ℕ) (A : Chart p w U) (r : ℝ) {g : Pt I.n → ℝ}
    (hg : ∀ i ∈ I.sites, |g i| ≤ 1) : Reader I.n d q r where
  value x k := Envelope.value I.sites I.present g (junction A) (extendsAt q A x k) (exp r)
  cap x k := Envelope.bound _ _ _ _ _ _ (exp_pos r).le hg
  periodic x x' k k' hx hk := by
    have e : extendsAt q A x k = extendsAt q A x' k' := by
      funext i
      simp only [extendsAt,same_residue hx,same_residue hk]
    rw [e]
  lip x k := Envelope.regular _ _ _ _ _ _ (exp_pos r).le

theorem realizes (hg : ∀ i ∈ I.sites, |g i| ≤ 1)
    (hm : ∀ i ∈ I.sites, ∀ j ∈ I.sites, matchesAt A q i j →
      |g i - g j| ≤ exp r * dist (junction A i) (junction A j)) :
    (ofSites q A r hg).Realizes A g := by
  intro i hi
  exact Envelope.at_node I.sites I.present g (junction A) (extendsAt q A i (height A i))
    (exp r) i hi ⟨fun _ => rfl,fun _ => rfl⟩ (abs_le.mp (hg i hi)).2 (hm i hi)

end Reader

theorem Twist.read (ht : Twist A r τ) (hr : 0 ≤ r) (g : ℂ → ℝ)
    (hg : ∀ z, |g z| ≤ ‖z‖) (hl : ∀ z z', |g z-g z'| ≤ ‖z-z'‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp r ∧
      ∃ V : Reader I.n d q r, V.Realizes A (fun x => g (τ x)) := by
  have hc i hi := (hg (τ i)).trans (ht.1 i hi)
  rcases ht.2 with ht|⟨_,q,hq,he,h⟩
  · refine ⟨1,by decide,by simpa using one_le_exp hr,Reader.ofSites 1 A r hc,
      Reader.realizes hc ?_⟩
    intro i hi j hj _
    simp only [ht i hi,ht j hj,sub_self,abs_zero]
    exact mul_nonneg (exp_pos _).le dist_nonneg
  refine ⟨q,hq,he,Reader.ofSites q A r hc,Reader.realizes hc ?_⟩
  intro i hi j hj hq'
  have h₀ := dist_nonneg (x:=junction A i) (y:=junction A j)
  obtain ⟨hu,hv⟩ := (Reader.dist_iff h₀).mp (le_refl _)
  exact (hl _ _).trans (h i hi j hj hq' _ h₀ hu hv)

end LiftLaw
end DN
end FourTerm

module

public import FourTermBound.DVRandomBound
public import FourTermBound.DVFreeBlock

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

/-- One-modulus comparisons from DN §3. The last half block is
used for the spatial test and the first N by last half mixed
rectangle for the quadratic test. -/
def Trials (call : Call p C δ w t I f U) (Q : Rule (Drawn A)) : Prop :=
  DQ.Random.Marginals Drawn.raw Q (fun _ => A.near (free_bounds call).1)
    (fun _ => A.far) (modulusLimit (budget p w)) (T p)

theorem rank_estimate (call : Call p C δ w t I f U) {Q : Rule (Drawn A)}
    (h : Trials call Q) : Q.prob (fun L => ¬ L.Good) ≤ exp (-((p:ℝ)^2)) := by
  obtain ⟨hr,hn,ha⟩ := free_bounds call
  obtain ⟨hz,hl⟩ := modulus_room call
  have he : A.a+rank p+2*p^2+4 ≤ width p := by have := A.outputs;omega
  exact DQ.Random.rank_loss Drawn.raw (fun _ => A.near hr) (fun _ => A.far) hn he
    hz hl call.late.upper (fun _ _ hp hd => cover_prime hp hd) h

end DN
open DN

/-- The uniform DI menu is a separate hypothesis. The other
remaining input asks for a single law, with two marginal
comparisons at each prime in place of any rank assumption. -/
def ToMarginal (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
    (call : Call p C δ w t I f U),
    ∃ (A : DN.Chart p w U) (Q : Rule (Drawn A)),
      δ*t/2 ≤ Q.prob (productive A.parameters (fun L => L.R.site) δ t f) ∧
      Trials call Q ∧ Returns Q

variable {C : ℕ} {c δ : ℝ}

theorem ToMarginal.sampler (h : ToMarginal C δ) : ToSampler C δ := by
  intro p w t I f d U call
  obtain ⟨A,Q,hu,he,hr⟩ := h _ _ _ _ _ _ _ call
  exact ⟨A,Q,hu,rank_estimate call he,hr⟩

theorem marginal_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Uniform C c) (h : ToMarginal C δ) : Claim :=
  sampler_conditional hC hc hc' hδ hd di h.sampler

end FourTerm

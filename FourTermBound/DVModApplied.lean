module

public import FourTermBound.DVTrim

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B P T
namespace DT
variable {p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

/-- The original finite modular average, after only the real and spatial
replacements. Retains the actual input slice, product and normalization. -/
def BeforeMod (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧
    ∃ (α : Type) (Q : Rule α) (Y : α → Label O),
      threshold (B p) S.μ / 6 ≤ Q.apply (fun z => (Y z).value M f)

lemma threshold_pos (S : Setup p w U m k) : 0 < threshold (B p) S.μ :=
  mul_pos S.μ_pos (exp_pos _)

theorem BeforeMod.reduce (h : BeforeMod M f) (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p)
    (g : DQ.Truncated M.D (B p)) : Adjusted O f := by
  obtain ⟨hf,α,Q,Y,hs⟩ := h
  obtain ⟨β,R,L,hL,hr⟩ := g
  let H : Trim M := ⟨β,R,L,hL,hr⟩
  let F (z : α) (l : H.α) := H.term (Y z) l
  have hp := threshold_pos S
  have he := Q.close (x:=threshold (B p) S.μ/100)
    (f:=fun z => (Y z).value M f)
    (g:=fun z => H.Q.apply (fun l => (F z l).price * (F z l).score f))
    (by positivity) (fun z _ => H.average_error (Y z) f hx hd hf)
  refine ⟨α × H.α,Q.prod H.Q,fun u => F u.1 u.2,?_⟩
  rw [Rule.prod_apply Q H.Q (fun z l => (F z l).price * (F z l).score f)]
  linarith only [hp,hs,(abs_le.mp he).2]

end DT
end FourTerm

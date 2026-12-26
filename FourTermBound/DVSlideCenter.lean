module

public import FourTermBound.DVSampleFits
public import FourTermBound.DVTwoProjections

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DS CX

namespace Signal
variable {k d n : ℕ}
def raise (g : Pair d k) (v : Vec k) : Pair d k := (g.1,g.2+v)

lemma raised_prod (J : Law d k) (g h : Pair d k) (v : Vec k) :
    J.prod (raise g v) h = raise (J.prod g h) v := by
  simp only [Law.prod,raise,Prod.mk.injEq,true_and]
  abel

def raised (F : Factor n d k) (v : Vec k) : Factor n d k :=
  { F with Z := fun j => { F.Z j with c := (F.Z j).c+v j } }

lemma raised_eval (F : Factor n d k) (v : Vec k) (s : Vec n) :
    (raised F v).eval s = raise (F.eval s) v := by
  refine Prod.ext rfl ?_
  funext j
  simp only [Factor.eval,raised,raise,values,Form.eval,Pi.add_apply]
  abel

lemma raise_cap {H : ℝ} (hh : 100 ≤ H) (g : Pair d k)
    (hd : Bounded g.1 (exp H/4)) (hk : Bounded g.2 (exp H/4))
    {v : Vec k} (hv : Bounded v 1) :
    Bounded (raise g v).1 (exp H/2) ∧ Bounded (raise g v).2 (exp H/2) := by
  refine ⟨fun i => (hd i).trans (by linarith only [exp_pos H]),fun j => ?_⟩
  apply (abs_add_le _ _).trans
  linarith only [hk j,hv j,hh,add_one_le_exp H]

end Signal
end FourTerm

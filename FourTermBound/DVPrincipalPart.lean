module

public import FourTermBound.DVHighPart
public import FourTermBound.DVDHIdentity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {G : Law d k} {H₀ : AddSubgroup (Vec k)}
  (g h : Orbit n d k)

def principal (g : Orbit n d k) (x : Pt n) : Signal.Pair d k :=
  (g.X x - g.X 0,fun i => high (fun y => g.Z y i) x)

lemma principal.still (p : Signal.Pair d k) (y : Pt n) :
    principal (DH.still n p) y = 0 := by
  refine Prod.ext (sub_self _) (funext fun i => ?_)
  exact high.affine (Affine.const (p.2 i)) y

lemma principal.pull (P : DI.Sample.Path n m) (y : Pt m) :
    principal (DH.pull g P) y = principal g (motion P.1 y) := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp only [principal,DH.pull,Function.comp_apply,site,map_zero,add_zero,Pi.sub_apply]
    exact increment (g.aff i) _ _
  · simp only [principal]
    rw [← high.translate (g.quad j) _ P.2]
    simp only [DH.pull,high,Function.comp_apply,site,map_neg,map_zero,add_zero]

lemma high.cross (G : Law d k) (y : Pt n) (i : Fin k) :
    high (fun x => G.cross (g.X x) (h.X x) i) y =
      G.cross (g.X y-g.X 0) (h.X y-h.X 0) i := by
  simp only [high,Law.cross,Pi.sub_apply,← sum_add_distrib,Finset.sum_div,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [reversed (g.aff j),reversed (h.aff l)]
  ring

lemma principal.product (G : Law d k) (y : Pt n) :
    principal (DH.product G g h) y = G.prod (principal g y) (principal h y) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [principal,DH.product,Law.prod]
    abel
  · simp only [principal,DH.product,Law.prod,Pi.add_apply,high.add]
    rw [high.cross]

end DH
end FourTerm

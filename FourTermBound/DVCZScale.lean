module

public import FourTermBound.DVCZAchieve
public import FourTermBound.DVCZControl

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize ShiftRoth.Pair.Optimize.Levels
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C U P : Finset G}

def Both (A V : Finset G) (b s : ℝ) :=
  (1+1/100 ≤ b*∑ x, smooth (mass A) V x ^ 2) ∧
  ∃ x, 1001/1000 * exp (s/100) ≤ b*smooth (mass A) V x

def Improvement (A : Finset G) (b L : ℝ) (Γ : Finset (CharG G)) (r τ : ℝ) :=
  ∃ s, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ Λ : Finset (CharG G), ∃ v, Reg (Γ ∪ Λ) v ∧
    size Λ ≤ increment L*s ∧ Paid r v τ ∧
    ∀ V ⊆ ball (Γ ∪ Λ) v, V.Nonempty → Both A V b s

theorem refine_set (sc : Scale L a) (bigA : 10^450 ≤ a)
    (rk : rankOK Γ (a^12)) (reg : Reg Γ r)
    (out : Strong.Found A (ball Γ r) b L) :
    Improvement A b L Γ r (8010*log a) := by
  obtain ⟨g,e,hg,gl,pe,lb,Z,sub,hz,cost,test⟩ := out
  obtain ⟨Λ,v,hv,card,charge,sp⟩ := Strong.control sc bigA rk reg hg gl hz sub cost
  obtain ⟨u,hu,pr,acc⟩ := Strong.increase_accuracy hv sp
    (by linarith only [bigA]) (by rw [sc.sq]; exact lb) pe
  refine ⟨max 1 (g/2),le_max_left _ _,max_le (by linarith only [sc.large])
    (by linarith only [gl,sc.large]),Λ,u,hu,card,
    (charge.trans pr).relax hu.pos.le (by linarith only [sc.log_nn]),?_⟩
  exact fun V hV hn => test _ hn (acc _ hV hn)

theorem energy_refine (sc : Scale L a) (bigA : 10^450 ≤ a)
    (rk : rankOK Γ (a^12)) (reg : Reg Γ r) (thin : Thin Γ (a^12) r u)
    (ha : A.Nonempty) (hb : 0 < b) (hd : exp (-L) ≤ size A/b)
    (hp : P.Nonempty) (hs : P ⊆ ball Γ r)
    (hc : Paid (size (ball Γ (r+slack Γ*r))) (size P) (Levels.budget L/1000))
    (he : 103/100 ≤ energy (corr A b) P P) :
    Improvement A b L Γ r (20000*log a) := by
  have hi := Strong.achieve (accounting sc bigA) (one_path sc reg thin) ha hb hd hp
    (show P ⊆ ball Γ (r+2*0*u) by simpa using hs) hc he
  obtain ⟨s,hj,hL,Λ,v,hv,hΛ,hv',hout⟩ := refine_set sc bigA rk thin.reg hi
  refine ⟨s,hj,hL,Λ,v,hv,hΛ,(thin.cost.trans hv').relax hv.pos.le ?_,hout⟩
  rw [log_pow]
  norm_num
  linarith only [sc.log_nn]

end CZ
end FourTerm

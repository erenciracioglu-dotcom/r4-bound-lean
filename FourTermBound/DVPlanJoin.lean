module

public import FourTermBound.DVLocalPlan

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k q r : ℕ} {D : System j s n a d k} {W : Inverse D}

lemma times_mul (q r : ℕ) (y : Pt a) : times q (times r y) = times (q*r) y := by
  ext l
  simp only [times,Nat.cast_mul,mul_assoc]

namespace Plan
variable (P : Plan W q) (R : Plan W r) (h : q.Coprime r)

def liftMat : Fin k → Pt a := fun l => glue q r (P.A l) (R.A l)

def join (h : q.Coprime r) : Plan W (q*r) where
  g t := P.g t * R.g t
  A := P.liftMat R
  pos t := Nat.mul_pos (P.pos t) (R.pos t)
  divides t := Nat.mul_dvd_mul (P.divides t) (R.divides t)
  periodic x y he := by
    rw [P.periodic _ _ (he.mod (dvd_mul_right q r)),R.periodic _ _ (he.mod (dvd_mul_left r q))]
  move := by
    intro i u v y
    choose f hf hf' ef using P.move i u v
    choose g hg hg' eg using R.move i u v
    let U t := f (times (R.g t) y) t
    let V t := g (times (P.g t) y) t
    let G t := glue q r (U t) (V t)
    have h₁ t : Matches q (G t) (U t) := glue_left h _ _
    have h₂ t : Matches r (G t) (V t) := glue_right h _ _
    have hp t : P.g (G t) = P.g t := (P.periodic _ _ (h₁ t)).trans (hf _ t)
    have hr t : R.g (G t) = R.g t := (R.periodic _ _ (h₂ t)).trans (hg _ t)
    refine ⟨G,fun t => by rw [hp,hr],?_,?_⟩
    · intro t z he
      have hu := (h₁ t).symm.trans ((he.mod (dvd_mul_right q r)).trans (h₁ z))
      have hv := (h₂ t).symm.trans ((he.mod (dvd_mul_left r q)).trans (h₂ z))
      have e₁ : P.g t = P.g z := by
        rw [← hp t,← hp z]
        exact P.periodic _ _ (he.mod (dvd_mul_right q r))
      have e₂ : R.g t = R.g z := by
        rw [← hr t,← hr z]
        exact R.periodic _ _ (he.mod (dvd_mul_left r q))
      unfold U at hu
      unfold V at hv
      rw [e₂] at hu
      rw [e₁] at hv
      exact join_match h (hf' _ _ _ hu) (hg' _ _ _ hv)
    intro t
    have e₁ := ef (times (R.g t) y) t
    have e₂ := eg (times (P.g t) y) t
    rw [times_mul] at e₁
    rw [times_mul,Nat.mul_comm (R.g t)] at e₂
    refine ⟨join_match h ((W.out_match (h₁ t) i u v).trans e₁.1)
      ((W.out_match (h₂ t) i u v).trans e₂.1),
      join_match h ((W.first_match (h₁ t) i u v).trans e₁.2.1)
        ((W.first_match (h₂ t) i u v).trans e₂.2.1),join_match h ?_ ?_⟩
    · apply ((W.last_match (h₁ t) i u v).trans e₁.2.2).trans
      exact (Matches.same _ _).add (glue_linear (Matches.same _ _) (fun _ => (glue_left h _ _).symm))
    · apply ((W.last_match (h₂ t) i u v).trans e₂.2.2).trans
      exact (Matches.same _ _).add (glue_linear (Matches.same _ _) (fun _ => (glue_right h _ _).symm))

lemma weight_join (h : q.Coprime r) (hq : 0 < q) (hr : 0 < r) :
    (P.join R h).weight = P.weight * R.weight := by
  let F (t : Pt D.m) := ((P.join R h).g t:ℝ)^(a+1)
  have hc : Cyclic (q*r) F := fun x y he => by
    unfold F
    rw [(P.join R h).periodic x y he]
  apply (glue_avg D.m h hq hr hc).trans
  unfold weight
  rw [← avg.mul_right]
  apply avg.congr
  intro x _
  rw [← avg.mul]
  apply avg.congr
  intro y _
  simp only [F,join,P.periodic _ _ (glue_left h x y),R.periodic _ _ (glue_right h x y),
    Nat.cast_mul,mul_pow]

end Plan
end DQ
end FourTerm

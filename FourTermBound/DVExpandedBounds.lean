module

public import FourTermBound.DVExpandFrame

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

variable {G : Law d k} {H₀ : AddSubgroup (Vec k)} {L B : ℝ}
  {K₀ : Vec d →ₗ[ℝ] Vec d}


def inserted (q : ℕ) (hi : ∀ u v, G.cross (K₀ u) (K₀ v) ∈ H₀) :
    Signal.Insertion G H₀ (d+k) :=
  ⟨expand k q K₀,fun _ _ => hi _ _⟩

variable (h : Param K₀ L)
  {hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀}

include h in
lemma Param.periods : (inserted q hi).Integral q := by
  intro p
  obtain ⟨z,hz⟩ := h.integral (fun j => p (Fin.castAdd k j))
  refine ⟨z,fun j => p (Fin.natAdd d j),Prod.ext ?_ rfl⟩
  change K₀ ((q:ℝ) • asReal (fun j => p (Fin.castAdd k j))) = _
  rw [map_smul,hz]
  ext i
  simp only [asReal,DQ.times,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]

include h in
lemma Param.bound (hp : 0 ≤ L) (hq : (q:ℝ) ≤ exp L) (hB : 2*L ≤ B) :
    (inserted q hi).Size B := by
  intro u t ht hu
  constructor
  · have hx : Bounded ((q:ℝ) • fun j : Fin d => u (Fin.castAdd k j)) ((q:ℝ)*t) := by
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hu _) (by positivity)
    intro i
    apply (h.size _ _ (by positivity) hx i).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht
    refine (mul_le_mul_of_nonneg_left hq (exp_pos L).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hB]
  · intro j
    exact (hu (Fin.natAdd d j)).trans (le_mul_of_one_le_left ht (one_le_exp
      (by linarith only [hp,hB])))

lemma inserted.commutes (g : Signal.Pair d k)
    (hc : ∀ u, F.G.cross (K₀ u) g.1 ∈ H₀) :
    (inserted q hi).Compatible g := fun _ => hc _

end DH
end FourTerm

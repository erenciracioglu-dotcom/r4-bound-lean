module

public import FourTermBound.DVSpectralLevel
public import FourTermBound.DVOrtho

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}
variable {c : (Pos j → ℤ) → ℂ}

open Grid

theorem orthogonal (hM : 0 < M) (v : Pos j → ℤ) (hv : ∀ i, |v i| < M) :
    (∑ x ∈ mesh j M, wave (summand (point M x) v)) =
      if v = 0 then (M:ℂ)^Fintype.card (Pos j) else 0 := by
  let d := Fintype.card (Pos j)
  let e : Fin d ≃ Pos j := (Fintype.equivFin _).symm
  let p : Fin d → ℕ := fun _ => M
  have hh := DJ.orthogonal (M:=p) (u:=v ∘ e) (fun _ => hM) (fun i => hv (e i))
  have hz : v ∘ e = 0 ↔ v = 0 := by
    constructor
    · intro h
      funext i
      obtain ⟨k,rfl⟩ := e.surjective i
      exact congrFun h k
    rintro rfl
    rfl
  simp only [hz,p,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow] at hh
  refine Eq.trans ?_ hh
  apply sum_bij' (fun x _ => x ∘ e) (fun y _ => y ∘ e.symm)
  · exact fun x hx => Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hx (e k)
  · exact fun y hy => Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hy (e.symm i)
  · intro x hx
    exact funext fun i => by simp
  · intro y hy
    exact funext fun i => by simp
  intro x _
  congr 1
  change (∑ i, point M x i * v i) = _
  rw [← e.sum_comp]
  exact sum_congr rfl fun i _ => mul_comm _ _

end Series
end Cubes
end FourTerm

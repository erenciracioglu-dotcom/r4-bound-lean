module

public import FourTermBound.DVDALocalAdd
public import FourTermBound.DVDACopy

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Model
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {S T : Finset G}
  {p q n m d : ℕ} {x y z : G} {L H : G →+ ℤ}

open DG.Progression
variable {M : Fin d → ℕ} {u v : Pt d} {i : Fin d} {g : Pt d → G}

open DG.Model Matrix

variable [DecidableEq G] {f : G →+ ℝ} {X : Finset (ZMod q)} {σ : Pt d →+ ZMod q}

theorem Copy.localize (h : Copy q S f X) (hi : Set.InjOn σ (box M 16))
    (hh : ∀ v ∈ box M 16, Four X (σ v)) :
    ∃ g : Pt d → G, LocalAdd M g ∧ Set.InjOn g (box M 16) ∧
      ∀ v ∈ box M 16, g v ∈ 2 • S - 2 • S := by
  choose! g hg using fun v hv => h.back (σ v) (hh v hv)
  refine ⟨g,?_,?_,fun v hv => (hg v hv).mem⟩
  · intro v hv w hw hvw
    symm
    apply Match.add h.safe (hg v hv) (hg w hw)
    rw [← map_add]
    exact hg _ hvw
  intro v hv w hw he
  apply hi hv hw
  have hy := hg w hw
  rw [← he] at hy
  exact (hg v hv).unique hy

theorem rows {g : Pt d → PairInt n} (h : LocalAdd M g) (hm : ∀ i, 0 < M i) :
    ∃ V R : Matrix (Fin d) (Fin n) ℤ, ∀ v ∈ box M 16, array V R v = g v := by
  let V := Matrix.of fun i : Fin d => (g (axis i)).1
  let R := Matrix.of fun i : Fin d => (g (axis i)).2
  refine ⟨V,R,fun v hv => ?_⟩
  rw [h.expand hm hv,array,vecMul_eq_sum,vecMul_eq_sum]
  apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd] <;> rfl

theorem get_box {S : Finset (PairInt n)} {f : PairInt n →+ ℝ} {b : ℝ}
    (h : Copy q S f X) (hi : Set.InjOn σ (box M 16)) (hh : ∀ v ∈ box M 16, Four X (σ v))
    (hm : ∀ i, 0 < M i) (hr : (d:ℝ) ≤ b^125)
    (hc : (S.card:ℝ) ≤ exp (b^166)*(box M 1).card) :
    Contains S b := by
  obtain ⟨g,hg,hj,hk⟩ := h.localize hi hh
  obtain ⟨V,R,he⟩ := rows hg hm
  refine ⟨d,V,R,M,hr,hm,?_,fun v hv => by rw [he v hv]; exact hk v hv,hc⟩
  intro v hv w hw eq
  rw [he v hv,he w hw] at eq
  exact hj hv hw eq

end DA.Model
end FourTerm

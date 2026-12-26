module

public import FourTermBound.DVDALatticeTrim
public import FourTermBound.DVDALatticeMix

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Lattice
open DD.Binary
variable {d k m n q : ℕ} {u v : Pt k} {p p' : Pt (d+1)}
  {Y : Fin k → Pt n} {ω : Fin k → ℝ} {F : Pt n → ℝ → Prop}
  {w r s : ℝ} {θ : Fin d → ℝ}

open ShiftRoth DG.Progression
variable [NeZero q] {Γ : Finset (CharG (ZMod q))}

def axisMap (q : ℕ) (Y : Fin k → Pt (d+1)) : Pt k →+ ZMod q where
  toFun v := (blend Y v 0 : ZMod q)
  map_zero' := by simp [blend]
  map_add' _ _ := by simp only [blend,Pi.add_apply,add_mul,sum_add_distrib,Int.cast_add]

lemma scale_le (h : m ≤ n) : (4*scale m)^m ≤ (4*scale n)^n := by
  have hn : (m:ℝ) ≤ n := by exact_mod_cast h
  have hs : 4*scale m ≤ 4*scale n := by unfold scale; linarith only [hn]
  exact (pow_le_pow_left₀ (by exact mul_nonneg (by norm_num) (scale_pos _).le) hs m).trans
    (pow_le_pow_right₀ (by unfold scale; linarith only [Nat.cast_nonneg (α:=ℝ) n]) h)

theorem cyclic (hw : Reg Γ w) :
    ∃ (m : ℕ) (M : Fin m → ℕ) (σ : Pt m →+ ZMod q),
      m ≤ Γ.card+1 ∧ (∀ i, 0 < M i) ∧ Set.InjOn σ (box M 16) ∧
      (∀ v ∈ box M 16, σ v ∈ ball Γ w) ∧
      size (ball Γ w) ≤ (4*scale (Γ.card+1))^(Γ.card+1)*(box M 1).card := by
  obtain ⟨c,hc⟩ := reading Γ
  obtain ⟨k,Y,ω,h,hv⟩ := hc.volume hw
  obtain ⟨m,Z,l,M,hz,hp,hs,hm⟩ := trim h (size_nonneg _) hv
  have ht (v) (hv : v ∈ box M 16) := blend_fits hz hw.pos.le (hs v hv)
  refine ⟨m,M,axisMap q Z,hz.size,hp,?_,fun v hv => hc.into (ht v hv),
    hm.trans (mul_le_mul_of_nonneg_right (scale_le h.size) (Nat.cast_nonneg _))⟩
  intro x hx y hy he
  exact free hz (inject hw.cap (ht x hx) (ht y hy) he)

end DA.Lattice
end FourTerm

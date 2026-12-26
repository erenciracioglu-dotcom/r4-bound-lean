module

public import FourTermBound.DVXReduce
public import FourTermBound.DVDAInside
public import FourTermBound.DVDATheorem
public import FourTermBound.DVProgRecovery

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DX
open DG DC DG.Progression
variable {J : Box} {b : ℝ} {D d : ℕ} {W : Residue J → ℝ}
  {V : Matrix (Fin d) (Fin J.n) ℤ} {M : Fin d → ℕ}

/-- The inverse theorem applied to the periodic copy of a function on the
cyclic group. -/
theorem periodic_found (h : DG.Model.SmallDoubling D) (hb : 100 ≤ b) (hd : (D:ℝ) ≤ b)
    (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b) (hw : ∀ y, |W y| ≤ 1)
    (hc : exp (-(b^40)) ≤ (dual J).cube (fun y => (W y:ℂ))) :
    Found J b (fun z => W (lower J z)) :=
  h.found hb hd hn hi (fun _ => hw _) (hc.trans (cube_lower J (fun y => (W y:ℂ))).ge)

/-- A function on the cyclic group with a large cube correlates with a
quadratic phase along a progression of the cyclic group. The progression
data are good in the padded group. -/
theorem residue_phase (h : DG.Model.SmallDoubling D) (hb : 100 ≤ b) (hd : (D:ℝ) ≤ b)
    (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b) (hw : ∀ y, |W y| ≤ 1)
    (hc : exp (-(b^40)) ≤ (dual J).cube (fun y => (W y:ℂ))) :
    ∃ (d : ℕ) (V : Matrix (Fin d) (Fin J.n) ℤ) (M : Fin d → ℕ) (c : Pt J.n)
        (Q : _root_.FourTerm.Quad d),
      Good J V M b ∧ exp (-(b^170))*Fintype.card (Padded J) ≤
        ‖∑ v ∈ box M 1, (W (project J (c + vecMul v V)):ℂ) * wave (Q.eval v)‖ := by
  obtain ⟨d,V,M,c,Q,hg,ht⟩ := periodic_found h hb hd hn hi hw hc
  refine ⟨d,V,M,c,Q,hg,?_⟩
  have he (v : Pt d) : lower J (Progression.point J V c v) = project J (c + vecMul v V) := by
    rw [Progression.point,Progression.linear,← map_add,lower_pad]
  simpa only [Progression.total,he] using ht

/-- The same with the absolute numerical threshold of the inverse theorem. -/
theorem residue_phase_abs (hD : (10:ℝ)^600 ≤ D) (hb : 100 ≤ b) (hd : (D:ℝ) ≤ b)
    (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b) (hw : ∀ y, |W y| ≤ 1)
    (hc : exp (-(b^40)) ≤ (dual J).cube (fun y => (W y:ℂ))) :
    ∃ (d : ℕ) (V : Matrix (Fin d) (Fin J.n) ℤ) (M : Fin d → ℕ) (c : Pt J.n)
        (Q : _root_.FourTerm.Quad d),
      Good J V M b ∧ exp (-(b^170))*Fintype.card (Padded J) ≤
        ‖∑ v ∈ box M 1, (W (project J (c + vecMul v V)):ℂ) * wave (Q.eval v)‖ :=
  residue_phase (DA.Model.small_doubling hD) hb hd hn hi hw hc

/-- A progression that is proper in the padded group on eight times its box
is injectively parameterized in the cyclic group on the box itself. -/
lemma inj_residue (h : Proper J V M) :
    Set.InjOn (fun v : Pt d => project J (vecMul v V)) (box M 1 : Set (Pt d)) := by
  intro u hu v hv he
  have hm : (4:ℤ) • (u - v) ∈ box M 8 := by
    apply Progression.mem.mpr
    intro i
    have h1 := abs_le.mp (Progression.mem.mp hu i)
    have h2 := abs_le.mp (Progression.mem.mp hv i)
    rw [abs_le]
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Int.cast_mul,Int.cast_sub,
      Int.cast_ofNat]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  have hq : Progression.linear J V ((4:ℤ) • (u - v)) = Progression.linear J V 0 := by
    rw [Progression.linear,Progression.linear,zero_vecMul,map_zero]
    funext i
    have hh : (((vecMul u V i - vecMul v V i : ℤ)) : ZMod (J.H i)) = 0 := by
      have ht := congrFun he i
      change ((vecMul u V i:ℤ) : ZMod (J.H i)) = ((vecMul v V i:ℤ) : ZMod (J.H i)) at ht
      rw [Int.cast_sub,ht,sub_self]
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
    have e1 : vecMul ((4:ℤ) • (u - v)) V i = 4*(vecMul u V i - vecMul v V i) := by
      rw [smul_vecMul,sub_vecMul]
      rfl
    rw [pad_apply,Pi.zero_apply]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨k,?_⟩
    rw [e1,hk]
    push_cast
    ring
  have hz : (4:ℤ) • (u - v) = 0 := h hm (has_zero M (by norm_num)) hq
  have hs : u - v = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact sub_eq_zero.mp hs

end DX
end FourTerm

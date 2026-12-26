module

public import FourTermBound.DVXCut
public import FourTermBound.DVXSharpSize

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

open Grid Matrix
namespace DX
open DG DC
variable {J : Box} {b r ρ : ℝ} {d : ℕ} {W : Residue J → ℝ}
  {V : Matrix (Fin d) (Fin J.n) ℤ} {m : Fin d → ℕ}

/-- A progression that is injectively parameterized in the padded group on
`8 * r` times its box is injectively parameterized in the cyclic group on
`r` times its box. -/
lemma inj_wide (hr : 0 ≤ r)
    (h : Set.InjOn (Progression.linear J V) (Progression.box m (8*r) : Set (Pt d))) :
    Set.InjOn (fun v : Pt d => project J (vecMul v V)) (Progression.box m r : Set (Pt d)) := by
  intro u hu v hv he
  have hm : (4:ℤ) • (u - v) ∈ Progression.box m (8*r) := by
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
  have hz : (4:ℤ) • (u - v) = 0 :=
    h hm (Progression.has_zero m (by positivity)) hq
  have hs : u - v = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact sub_eq_zero.mp hs

/-- Logarithmic loss in the correlation of a cell. -/
def cellGap (b : ℝ) := sharpGap b + 4*DG.Model.sharpRank b

lemma sharpRank_nonneg (b : ℝ) : 0 ≤ DG.Model.sharpRank b := by
  unfold DG.Model.sharpRank DA.Price.level
  positivity

lemma cellGap_nonneg (hD : (10:ℝ)^600 ≤ b) : 0 ≤ cellGap b := by
  unfold cellGap
  linarith only [sharpGap_nonneg hD,sharpRank_nonneg b]

lemma five_pow (hd : (d:ℝ) ≤ ρ) : (5:ℝ)^d ≤ exp (4*ρ) := by
  have h5 : (5:ℝ) ≤ exp 4 := by linarith only [add_one_le_exp (4:ℝ)]
  calc (5:ℝ)^d ≤ (exp 4)^d := pow_le_pow_left₀ (by norm_num) h5 d
    _ = exp (d*4) := (exp_nat_mul 4 d).symm
    _ ≤ exp (4*ρ) := exp_monotone (by linarith only [hd])

/-- A cell: a progression of the cyclic group with a quadratic phase and a
choice of real or imaginary part, injectively parameterized in the padded
group on 24 times its box (so in the cyclic group on 3 times its box), of
sharp rank, and not too small. Sides of length zero are allowed. -/
structure Cell (J : Box) (b : ℝ) where
  d : ℕ
  V : Matrix (Fin d) (Fin J.n) ℤ
  m : Fin d → ℕ
  c : Pt J.n
  Q : _root_.FourTerm.Quad d
  im : Bool
  wide : Set.InjOn (Progression.linear J V) (Progression.box m 24 : Set (Pt d))
  small : (d:ℝ) ≤ DG.Model.sharpRank b
  dense : exp (-(cellGap b))*Fintype.card (Padded J) ≤ (Progression.box m 1).card

def Cell.value (A : Cell J b) (y : Residue J) : ℂ := phase J A.V A.m A.c A.Q y

def Cell.read (A : Cell J b) (y : Residue J) : ℝ :=
  if A.im then (A.value y).im else (A.value y).re

lemma Cell.proper (A : Cell J b) : Progression.Proper J A.V A.m :=
  Set.InjOn.mono (Finset.coe_subset.mpr (Progression.box_mono (by norm_num))) A.wide

/-- In the cyclic group a cell is injectively parameterized on three times
its box. -/
lemma Cell.inj (A : Cell J b) :
    Set.InjOn (fun v : Pt A.d => project J (vecMul v A.V))
      (Progression.box A.m 3 : Set (Pt A.d)) :=
  inj_wide (by norm_num) (by
    have e : (8:ℝ)*3 = 24 := by norm_num
    rw [e]
    exact A.wide)

lemma Cell.read_cap (A : Cell J b) (y : Residue J) : |A.read y| ≤ 1 := by
  have h := phase_norm (c := A.c) (Q := A.Q) A.proper y
  unfold Cell.read
  split
  · exact (Complex.abs_im_le_norm _).trans h
  · exact (Complex.abs_re_le_norm _).trans h

/-- The inverse theorem on the cyclic group with a cell: a bounded function
with a large cube correlates with the real or the imaginary part of the
phase of a cell. -/
theorem cell_inverse (hD : (10:ℝ)^600 ≤ b) (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b)
    (hw : ∀ y, |W y| ≤ 1)
    (hc : exp (-(b^40)) ≤ (dual J).cube (fun y => (W y:ℂ))) :
    ∃ A : Cell J b, exp (-(cellGap b)) ≤ |avg univ (fun y => W y * A.read y)| := by
  obtain ⟨d,V,M,c,Q,hg,hr,_,ht⟩ := residue_sharp hD hi hw hc
  obtain ⟨u,k,hk,_,hp⟩ := cell_pigeon
    (fun v => (W (project J (c + vecMul v V)):ℂ) * wave (Q.eval v)) M
  obtain ⟨Q',hQ'⟩ := quadratic_shift (⟨Q,fun _ => rfl⟩ : Quadratic fun x => Q.eval x) u
  have hterm : ∑ w ∈ Progression.box k 1,
        (W (project J (c + vecMul (u+w) V)):ℂ) * wave (Q.eval (u+w)) =
      ∑ w ∈ Progression.box k 1,
        (W (project J ((c + vecMul u V) + vecMul w V)):ℂ) * wave (Q'.eval w) := by
    apply sum_congr rfl
    intro w _
    have e : Q'.eval w = Q.eval (u + w) := (hQ' w).trans (congrArg Q.eval (add_comm w u))
    rw [add_vecMul,← add_assoc,e]
  have hp' : ‖∑ v ∈ Progression.box M 1,
        (W (project J (c + vecMul v V)):ℂ) * wave (Q.eval v)‖ ≤
      5^d * ‖∑ w ∈ Progression.box k 1,
        (W (project J ((c + vecMul u V) + vecMul w V)):ℂ) * wave (Q'.eval w)‖ := by
    rw [← hterm]
    exact hp
  have hsmall : exp (-(cellGap b))*Fintype.card (Padded J) ≤
      ‖∑ w ∈ Progression.box k 1,
        (W (project J ((c + vecMul u V) + vecMul w V)):ℂ) * wave (Q'.eval w)‖ := by
    have h5 := five_pow hr
    have e : exp (-(cellGap b)) =
        exp (-(4*DG.Model.sharpRank b)) * exp (-(sharpGap b)) := by
      rw [← exp_add]
      unfold cellGap
      congr 1
      ring
    rw [e,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (ht.trans hp') (exp_pos _).le).trans
    rw [← mul_assoc]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact h5
  have hbox : ‖∑ w ∈ Progression.box k 1,
        (W (project J ((c + vecMul u V) + vecMul w V)):ℂ) * wave (Q'.eval w)‖ ≤
      (Progression.box k 1).card := by
    calc ‖∑ w ∈ Progression.box k 1,
          (W (project J ((c + vecMul u V) + vecMul w V)):ℂ) * wave (Q'.eval w)‖ ≤ _ :=
        norm_sum_le _ _
      _ ≤ ∑ _w ∈ Progression.box k 1, (1:ℝ) := sum_le_sum fun w _ => by
        rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
        exact hw _
      _ = (Progression.box k 1).card := by rw [sum_const,nsmul_eq_mul,mul_one]
  have hwide : Set.InjOn (Progression.linear J V) (Progression.box k 24 : Set (Pt d)) := by
    refine Set.InjOn.mono ?_ hg.proper
    intro v hv
    rw [mem_coe,Progression.mem] at hv ⊢
    intro i
    have hki : (3:ℝ) * k i ≤ M i := by exact_mod_cast hk i
    linarith only [hv i,hki]
  obtain ⟨im,hpick⟩ := phase_pick (V := V) (M := k) (c := c + vecMul u V) (Q := Q')
    hn W (exp_pos _).le hsmall
  exact ⟨⟨d,V,k,c + vecMul u V,Q',im,hwide,hr,hsmall.trans hbox⟩,hpick⟩

end DX
end FourTerm

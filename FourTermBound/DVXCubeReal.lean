module

public import FourTermBound.DVXCubeEight
public import FourTermBound.DVXCyclicInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG DC

section group
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The cube quantity of the inverse theorem is the normalized 3-cube sum. -/
theorem cube_bridge (C : Pairing G) (f : G → ℂ) :
    C.cube f = cubeSum f / (Fintype.card G : ℝ)^4 := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hd : ∀ h : G, Pairing.diff f h = fun x => conj (diff f h x) := by
    intro h
    funext x
    rw [diff_apply,map_mul,Complex.conj_conj]
    exact mul_comm _ _
  have he : ∀ h : G, ∑ ξ, ‖C.coeff (Pairing.diff f h) ξ‖^4 = energy C (diff f h) := by
    intro h
    rw [hd h]
    exact energy_conj C (diff f h)
  have h1 : C.cube f = (∑ h : G, energy C (diff f h)) / (Fintype.card G : ℝ) := by
    unfold Pairing.cube avg
    rw [card_univ]
    exact congrArg (fun s => s / (Fintype.card G : ℝ)) (sum_congr rfl fun h _ => he h)
  rw [h1,cubeSum_energy C f,div_eq_div_iff hc.ne' (pow_pos hc 4).ne']
  ring

/-- The 3-cube sum of one function with its last corner replaced. -/
def lastSum (v a : G → ℂ) : ℂ :=
  eightSum v (fun x => conj (v x)) (fun x => conj (v x)) v
    (fun x => conj (v x)) v v a

lemma cubeSum_last (v : G → ℂ) :
    cubeSum v = (lastSum v (fun x => conj (v x))).re := by
  have key : ∀ h : G, square (diff v h) (fun x => conj (diff v h x))
      (fun x => conj (diff v h x)) (diff v h) =
      square (fun x => v x * conj (v (x + h))) (fun x => conj (v x) * v (x + h))
        (fun x => conj (v x) * v (x + h)) (fun x => v x * conj (v (x + h))) := by
    intro h
    have e1 : (fun x => conj (diff v h x)) = fun x => conj (v x) * v (x + h) := by
      funext x
      rw [diff_apply,map_mul,Complex.conj_conj]
    have e2 : diff v h = fun x => v x * conj (v (x + h)) := by
      funext x
      exact diff_apply v h x
    rw [e1,e2]
  unfold cubeSum lastSum eightSum
  rw [Complex.re_sum]
  exact sum_congr rfl fun h _ => congrArg Complex.re (key h)

lemma eightSum_last (p₀ p₁ p₂ p₃ q₀ q₁ q₂ a b : G → ℂ) (c : ℂ) :
    eightSum p₀ p₁ p₂ p₃ q₀ q₁ q₂ (fun x => a x + c * b x) =
      eightSum p₀ p₁ p₂ p₃ q₀ q₁ q₂ a + c * eightSum p₀ p₁ p₂ p₃ q₀ q₁ q₂ b := by
  unfold eightSum square
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun h _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => ?_
  ring

lemma lastSum_bound (C : Pairing G) {v a : G → ℂ} (hv : ∀ x, ‖v x‖ ≤ 1)
    (ha : ∀ x, ‖a x‖ ≤ 1) :
    ‖lastSum v a‖^16 ≤ (Fintype.card G : ℝ)^60 * cubeSum a := by
  have hv' : ∀ x, ‖conj (v x)‖ ≤ 1 := fun x => (RCLike.norm_conj (v x)).trans_le (hv x)
  exact eight_bound C hv hv' hv' hv hv' hv hv ha

lemma conj_parts (z : ℂ) : conj z = (z.re : ℂ) + (-Complex.I) * (z.im : ℂ) := by
  apply Complex.ext <;> simp

/-- From complex to real: a bounded function with a large 3-cube sum has a
real or an imaginary part with a large 3-cube sum. -/
theorem cube_real_split (C : Pairing G) {v : G → ℂ} (hv : ∀ x, ‖v x‖ ≤ 1) :
    ∃ P : ℂ →ₗ[ℝ] ℝ, (P = Complex.reLm ∨ P = Complex.imLm) ∧ (∀ z, |P z| ≤ ‖z‖) ∧
      (cubeSum v / 2)^16 ≤
        (Fintype.card G : ℝ)^60 * cubeSum (fun x => ((P (v x) : ℝ) : ℂ)) := by
  have hsplit : lastSum v (fun x => conj (v x)) =
      lastSum v (fun x => ((v x).re : ℂ)) +
        (-Complex.I) * lastSum v (fun x => ((v x).im : ℂ)) := by
    have e : (fun x => conj (v x)) =
        fun x => ((v x).re : ℂ) + (-Complex.I) * ((v x).im : ℂ) :=
      funext fun x => conj_parts (v x)
    rw [e]
    exact eightSum_last _ _ _ _ _ _ _ _ _ _
  have h0 : cubeSum v ≤ ‖lastSum v (fun x => ((v x).re : ℂ))‖ +
      ‖lastSum v (fun x => ((v x).im : ℂ))‖ := by
    rw [cubeSum_last v,hsplit]
    calc (lastSum v (fun x => ((v x).re : ℂ)) +
            (-Complex.I) * lastSum v (fun x => ((v x).im : ℂ))).re
        ≤ ‖lastSum v (fun x => ((v x).re : ℂ)) +
            (-Complex.I) * lastSum v (fun x => ((v x).im : ℂ))‖ := Complex.re_le_norm _
      _ ≤ ‖lastSum v (fun x => ((v x).re : ℂ))‖ +
            ‖(-Complex.I) * lastSum v (fun x => ((v x).im : ℂ))‖ := norm_add_le _ _
      _ = ‖lastSum v (fun x => ((v x).re : ℂ))‖ +
            ‖lastSum v (fun x => ((v x).im : ℂ))‖ := by
          rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
  have hre : ∀ x, ‖((v x).re : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hv x)
  have him : ∀ x, ‖((v x).im : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hv x)
  have hb1 := lastSum_bound C hv hre
  have hb2 := lastSum_bound C hv him
  have hX : 0 ≤ cubeSum v / 2 := div_nonneg (cubeSum_nonneg C v) (by norm_num)
  by_cases hc : ‖lastSum v (fun x => ((v x).im : ℂ))‖ ≤ ‖lastSum v (fun x => ((v x).re : ℂ))‖
  · refine ⟨Complex.reLm,Or.inl rfl,fun z => Complex.abs_re_le_norm z,?_⟩
    have h2 : cubeSum v / 2 ≤ ‖lastSum v (fun x => ((v x).re : ℂ))‖ := by
      linarith only [h0,hc]
    exact (pow_le_pow_left₀ hX h2 16).trans hb1
  · refine ⟨Complex.imLm,Or.inr rfl,fun z => Complex.abs_im_le_norm z,?_⟩
    have h2 : cubeSum v / 2 ≤ ‖lastSum v (fun x => ((v x).im : ℂ))‖ := by
      linarith only [h0,hc]
    exact (pow_le_pow_left₀ hX h2 16).trans hb2

end group

lemma split_norm {X Y N : ℝ} (hN : 0 < N) (h : (X/2)^16 ≤ N^60 * Y) :
    (X / N^4 / 2)^16 ≤ Y / N^4 := by
  have ht : X / N^4 / 2 * N^4 = X / 2 := by
    rw [div_right_comm,div_mul_cancel₀ _ (pow_pos hN 4).ne']
  rw [le_div_iff₀ (pow_pos hN 4)]
  refine le_of_mul_le_mul_left ?_ (pow_pos hN 60)
  calc N^60 * ((X / N^4 / 2)^16 * N^4) = (X / N^4 / 2 * N^4)^16 := by ring
    _ = (X/2)^16 := by rw [ht]
    _ ≤ N^60 * Y := h

/-- The box with every side multiplied by four. Its cyclic group is the
padded group of the original box. -/
def quadBox (I : Box) : Box :=
  ⟨I.n,fun i => 4 * I.H i,fun i => Nat.mul_pos (by decide) (I.pos i)⟩

lemma quad_sites (I : Box) {x : Pt I.n} (hx : x ∈ I.sites) : x ∈ (quadBox I).sites := by
  refine ((quadBox I).mem x).mpr fun i => ?_
  have h1 := (I.mem x).mp hx i
  refine ⟨h1.1,?_⟩
  show x i < ((4 * I.H i : ℕ) : ℤ)
  push_cast
  linarith only [h1.1,h1.2]

lemma read_pad (I : Box) {x : Pt I.n} (hx : x ∈ I.sites) :
    read (quadBox I) (pad I x) = x :=
  read_project (J := quadBox I) (quad_sites I hx)

/-- A sum over the padded group against a linear part of a zero extension
is a sum over the box. -/
lemma lift_part_sum (I : Box) (P : ℂ →ₗ[ℝ] ℝ) (f : Pt I.n → ℂ) (T : Pt I.n → ℝ) :
    ∑ u : Padded I, P (lift I f u) * T (read (quadBox I) u) =
      ∑ x ∈ I.sites, P (f x) * T x := by
  have h1 : ∀ u : Padded I, P (lift I f u) * T (read (quadBox I) u) =
      ∑ x ∈ I.sites, if pad I x = u then P (f x) * T (read (quadBox I) u) else 0 := by
    intro u
    unfold lift
    rw [map_sum,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hp
    · rfl
    · rw [map_zero,zero_mul]
  rw [sum_congr rfl (fun u _ => h1 u),sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_ite_eq univ (pad I x) (fun u => P (f x) * T (read (quadBox I) u))]
  simp only [mem_univ,↓reduceIte]
  rw [read_pad I hx]

/-- The inverse theorem for a zero extension from the box: a bounded
function on the box whose zero extension has a large 3-cube sum has a real
or an imaginary part that correlates on the box with a test with one
central coordinate. -/
theorem lift_inverse (I : Box) {c : ℝ} (hc : (10:ℝ)^600 ≤ c) (hn : 0 < I.n)
    (hi : (I.n:ℝ) ≤ c) {f : Pt I.n → ℂ} (hf : ∀ x ∈ I.sites, ‖f x‖ ≤ 1)
    (hk : exp (-(c^40)) ≤
      (cubeSum (lift I f) / (Fintype.card (Padded I) : ℝ)^4 / 2)^16) :
    ∃ (P : ℂ →ₗ[ℝ] ℝ) (m : ℕ) (F : Test m 1) (g : Orbit I.n m 1),
      (P = Complex.reLm ∨ P = Complex.imLm) ∧ Data F (4*c^185) ∧
      exp (-(c^172)) * (Fintype.card (Padded I) : ℝ) ≤
        |∑ x ∈ I.sites, P (f x) * g.test F x| := by
  have hN : (0:ℝ) < Fintype.card (Padded I) := by exact_mod_cast Fintype.card_pos
  obtain ⟨P,hP,hPn,hs⟩ := cube_real_split (pairing I) (lift_le_one I hf)
  have hw : ∀ u : Padded I, |P (lift I f u)| ≤ 1 := fun u =>
    (hPn _).trans (lift_le_one I hf u)
  have hsn : (cubeSum (lift I f) / (Fintype.card (Padded I) : ℝ)^4 / 2)^16 ≤
      cubeSum (fun u : Padded I => ((P (lift I f u) : ℝ) : ℂ)) /
        (Fintype.card (Padded I) : ℝ)^4 := split_norm hN hs
  have hcube : exp (-(c^40)) ≤ (dual (quadBox I)).cube
      (fun y : Residue (quadBox I) => ((P (lift I f y) : ℝ) : ℂ)) := by
    rw [cube_bridge (dual (quadBox I))]
    exact hk.trans hsn
  have h100 : (100:ℝ) ≤ c := by
    refine le_trans ?_ hc
    calc (100:ℝ) = 10^2 := by norm_num
      _ ≤ 10^600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hD : (10:ℝ)^600 ≤ ((10^600 : ℕ) : ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
  have hd : (((10^600 : ℕ) : ℝ)) ≤ c := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact hc
  obtain ⟨m,F,g,hF,hav⟩ := cyclic_inverse_abs (J := quadBox I)
    (W := fun y => P (lift I f y)) hD h100 hd hn hi hw hcube
  refine ⟨P,m,F,g,hP,hF,?_⟩
  have hsum : (av fun y : Residue (quadBox I) =>
      P (lift I f y) * g.test F (read (quadBox I) y)) =
      (∑ x ∈ I.sites, P (f x) * g.test F x) / (Fintype.card (Padded I) : ℝ) := by
    unfold av avg
    rw [card_univ]
    exact congrArg (fun s => s / (Fintype.card (Padded I) : ℝ))
      (lift_part_sum I P f (fun x => g.test F x))
  rw [hsum,abs_div,abs_of_pos hN,le_div_iff₀ hN] at hav
  exact hav

end DX
end FourTerm

module

public import FourTermBound.DVXSharpDim
public import FourTermBound.DVXDiffSlice

@[expose] public section

/-!
# A vertical mode along an orbit has differences in the hull of linear phases

Written by Claude (step C2 for `SampleContacts`, the slice side by differencing).
For a vertical mode `T` with row `u` and an orbit `g`, the function
`z ↦ modeValue g u T z * conj (modeValue g u T (z + s))` is, for every shift `s`,
within `4 * exp (-E)` of a combination of linear phases with total weight at most
`4 * exp (14*D₀*E) + 2`.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

open Grid DJ
open scoped ComplexConjugate

variable {m d k : ℕ}

/-- A combination of linear phases with total weight at most `L`. -/
def PhaseSum (m : ℕ) (L : ℝ) (P : Pt m → ℂ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → ℂ) (χ : Fin N → Pt m → ℂ),
    (∑ j, ‖c j‖) ≤ L ∧ (∀ j, Phase m (χ j)) ∧ ∀ z, P z = ∑ j, c j * χ j z

lemma PhaseSum.zero (m : ℕ) : PhaseSum m 0 (fun _ => 0) :=
  ⟨0,Fin.elim0,Fin.elim0,by simp,fun j => j.elim0,fun z => by simp⟩

lemma PhaseSum.single {χ : Pt m → ℂ} (hχ : Phase m χ) (c : ℂ) :
    PhaseSum m ‖c‖ (fun z => c * χ z) :=
  ⟨1,fun _ => c,fun _ => χ,by simp,fun _ => hχ,fun z => by simp⟩

lemma PhaseSum.add {L₁ L₂ : ℝ} {P₁ P₂ : Pt m → ℂ} (h₁ : PhaseSum m L₁ P₁)
    (h₂ : PhaseSum m L₂ P₂) : PhaseSum m (L₁ + L₂) (fun z => P₁ z + P₂ z) := by
  obtain ⟨N₁,c₁,χ₁,hL₁,hχ₁,hP₁⟩ := h₁
  obtain ⟨N₂,c₂,χ₂,hL₂,hχ₂,hP₂⟩ := h₂
  refine ⟨N₁ + N₂,Fin.append c₁ c₂,Fin.append χ₁ χ₂,?_,?_,fun z => ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    exact add_le_add hL₁ hL₂
  · intro j
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact hχ₁ i
    | right i =>
      rw [Fin.append_right]
      exact hχ₂ i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    rw [hP₁ z,hP₂ z]

lemma PhaseSum.sum {ι : Type} (S : Finset ι) (L : ι → ℝ) (P : ι → Pt m → ℂ)
    (h : ∀ i ∈ S, PhaseSum m (L i) (P i)) :
    PhaseSum m (∑ i ∈ S, L i) (fun z => ∑ i ∈ S, P i z) := by
  revert h
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact PhaseSum.zero m
  · intro a S' ha ih h
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S')).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma asReal_neg (p : Pt d) : asReal (-p) = -asReal p := by
  funext i
  simp [asReal]

/-- A wave of an integer row along the horizontal part of an orbit, times a
linear phase with a constant, is a constant of modulus one times a linear phase. -/
lemma row_wave (g : Orbit m d k) (ν : Pt d) (γ : ℝ) (a : Fin m → ℝ) :
    ∃ (c : ℂ) (χ : Pt m → ℂ), ‖c‖ = 1 ∧ Phase m χ ∧
      ∀ z : Pt m, wave (rowValue ν (g.X z)) * wave (γ + ∑ i, a i * (z i : ℝ)) = c * χ z := by
  obtain ⟨β,a',h'⟩ := orbit_row g (fun l => (ν l : ℝ))
  obtain ⟨χ,hχ,hw⟩ := affine_phase (β + γ) (fun i => a' i + a i)
  refine ⟨wave (β + γ),χ,by rw [wave.norm],hχ,fun z => ?_⟩
  rw [← hw z,← wave.add]
  congr 1
  have e : rowValue ν (g.X z) = β + ∑ i, a' i * (z i : ℝ) := h' z
  rw [e]
  simp only [add_mul,sum_add_distrib]
  ring

/-- The size of the linear correction of a pair function. -/
lemma kappa_sum_le {G : Law d k} {u : Pt k} {v' : Vec d} {R M : ℝ} (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hu : smallRow u R) (hΩ : ∀ i j l, |(G.Ω i j l : ℝ)| ≤ M)
    (hv : Bounded v' 1) :
    (∑ l, |kappa G u v' l|) ≤ (d:ℝ) * ((k:ℝ) * ((d:ℝ) * (R * M))) := by
  have hterm : ∀ l, |kappa G u v' l| ≤ (k:ℝ) * ((d:ℝ) * (R * M)) := by
    intro l
    unfold kappa
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ i, (u j : ℝ) * (G.Ω j i l : ℝ) * v' i|
        ≤ ∑ _j : Fin k, (d:ℝ) * (R * M) := by
          refine sum_le_sum fun j _ => ?_
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i, |(u j : ℝ) * (G.Ω j i l : ℝ) * v' i|
              ≤ ∑ _i : Fin d, R * M := by
                refine sum_le_sum fun i _ => ?_
                rw [abs_mul,abs_mul]
                calc |(u j : ℝ)| * |(G.Ω j i l : ℝ)| * |v' i| ≤ R * M * 1 :=
                      mul_le_mul (mul_le_mul (hu j) (hΩ j i l) (abs_nonneg _) hR) (hv i)
                        (abs_nonneg _) (mul_nonneg hR hM)
                  _ = R * M := mul_one _
            _ = (d:ℝ) * (R * M) := by
                rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ = (k:ℝ) * ((d:ℝ) * (R * M)) := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc (∑ l, |kappa G u v' l|) ≤ ∑ _l : Fin d, (k:ℝ) * ((d:ℝ) * (R * M)) :=
        sum_le_sum fun l _ => hterm l
    _ = (d:ℝ) * ((k:ℝ) * ((d:ℝ) * (R * M))) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

variable {F : Test d k} {u : Pt k} {T : Vec d → ℂ}

/-- The differences of a vertical mode along an orbit lie in the hull of linear
phases, with an explicit weight and error. -/
theorem mode_diff {b₁ S B E D₀ : ℝ} (h : Mode F b₁ u T) (g : Orbit m d k)
    (hS : ∀ v' : Vec d, Bounded v' 1 → (∑ l, |kappa F.G u v' l|) ≤ S)
    (hD : (d:ℝ) ≤ D₀) (hB : 100 ≤ B) (hd : (d:ℝ) ≤ B) (hΛ : 2 + 2 * exp b₁ + 8 * S ≤ 2 * exp B)
    (hE : B ≤ E) :
    DiffHull m (4 * exp (14*D₀*E) + 2) (4 * exp (-E)) (modeValue g u T) := by
  intro s
  obtain ⟨p,hp⟩ := floor_reduce (g.X s - g.X 0)
  obtain ⟨v',hv'⟩ : ∃ v' : Vec d, v' = g.X s - g.X 0 + asReal p := ⟨_,rfl⟩
  rw [← hv'] at hp
  have hvv : v' + asReal (-p) = g.X s - g.X 0 := by
    rw [hv',asReal_neg,add_neg_cancel_right]
  obtain ⟨c₀,μ,hform⟩ := mode_shift_form h v' (-p)
  obtain ⟨β₁,a₁,h₁⟩ := orbit_row g μ
  obtain ⟨β₂,a₂,h₂⟩ := quad_shift g u s
  have hΛ' : 2 + 2 * exp b₁ + 8 * ∑ l, |kappa F.G u v' l| ≤ 2 * exp B := by
    linarith only [hΛ,hS v' hp]
  have hlip : ∀ (z w : Vec d) (r : ℝ), 0 ≤ r → Bounded (z - w) r →
      ‖pairH F u T v' z - pairH F u T v' w‖ ≤
        (2 + 2 * exp b₁ + 8 * ∑ l, |kappa F.G u v' l|) * r :=
    fun z w r hr hd' => pairH_lip h hp z w hr hd'
  obtain ⟨R₁,c₁,hc₁,hcard₁,happ₁⟩ := flat_trig_dim (φ := fun x => (pairH F u T v' x).re)
    (fun x => (Complex.abs_re_le_norm _).trans (pairH_cap h v' x))
    (fun x q => by rw [pairH_periodic h v' x q])
    (fun z w r hr hd' => by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hlip z w r hr hd')) hB hd hΛ' hE hD
  obtain ⟨R₂,c₂,hc₂,hcard₂,happ₂⟩ := flat_trig_dim (φ := fun x => (pairH F u T v' x).im)
    (fun x => (Complex.abs_im_le_norm _).trans (pairH_cap h v' x))
    (fun x q => by rw [pairH_periodic h v' x q])
    (fun z w r hr hd' => by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hlip z w r hr hd')) hB hd hΛ' hE hD
  -- the product of the mode with the conjugate of its shift
  have hmain : ∀ z : Pt m, modeValue g u T z * conj (modeValue g u T (z + s)) =
      pairH F u T v' (g.X z) *
        wave (c₀ + β₁ - β₂ + ∑ i, (a₁ i - a₂ i) * (z i : ℝ)) := by
    intro z
    have e₁ : g.X (z + s) = g.X z + (v' + asReal (-p)) := by
      rw [hvv]
      exact orbit_shift g z s
    have w₁ : wave (c₀ + β₁ - β₂ + ∑ i, (a₁ i - a₂ i) * (z i : ℝ)) =
        wave (c₀ + ∑ l, μ l * g.X z l) *
          (wave (rowValue u (g.Z z)) * conj (wave (rowValue u (g.Z (z + s))))) := by
      rw [← wave.sub,← wave.add]
      congr 1
      rw [h₁ z]
      have h₂' := h₂ z
      simp only [sub_mul,sum_sub_distrib]
      linarith only [h₂']
    show T (g.X z) * wave (rowValue u (g.Z z)) *
        conj (T (g.X (z + s)) * wave (rowValue u (g.Z (z + s)))) = _
    rw [w₁,e₁,map_mul,← mul_assoc (pairH F u T v' (g.X z)),← hform (g.X z)]
    ring
  -- the pair function is close to a trigonometric polynomial
  have hQ : ∀ x : Vec d, ‖pairH F u T v' x -
      ((∑ ν ∈ R₁, 2 * c₁ ν * wave (rowValue ν x) - 1) +
        (∑ ν ∈ R₂, 2 * c₂ ν * wave (rowValue ν x) - 1) * Complex.I)‖ ≤ 4 * exp (-E) := by
    intro x
    have e : pairH F u T v' x - ((∑ ν ∈ R₁, 2 * c₁ ν * wave (rowValue ν x) - 1) +
        (∑ ν ∈ R₂, 2 * c₂ ν * wave (rowValue ν x) - 1) * Complex.I) =
        ((((pairH F u T v' x).re : ℝ) : ℂ) -
            (∑ ν ∈ R₁, 2 * c₁ ν * wave (rowValue ν x) - 1)) +
          ((((pairH F u T v' x).im : ℝ) : ℂ) -
            (∑ ν ∈ R₂, 2 * c₂ ν * wave (rowValue ν x) - 1)) * Complex.I := by
      linear_combination (-1 : ℂ) * Complex.re_add_im (pairH F u T v' x)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one]
    linarith only [happ₁ x,happ₂ x]
  -- every wave along the orbit, times the common phase, is a linear phase
  choose cR χR hcR hχR hwR using
    fun ν : Pt d => row_wave g ν (c₀ + β₁ - β₂) (fun i => a₁ i - a₂ i)
  obtain ⟨χ₀,hχ₀,hw₀⟩ := affine_phase (m := m) (c₀ + β₁ - β₂) (fun i => a₁ i - a₂ i)
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  have hb₁ : ∑ ν ∈ R₁, ‖2 * c₁ ν * cR ν‖ ≤ 2 * exp (14*D₀*E) := by
    calc ∑ ν ∈ R₁, ‖2 * c₁ ν * cR ν‖ ≤ ∑ _ν ∈ R₁, (2:ℝ) := by
          refine sum_le_sum fun ν hν => ?_
          rw [norm_mul,norm_mul,hcR ν,mul_one,h2]
          linarith only [hc₁ ν hν]
      _ = 2 * (R₁.card : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ 2 * exp (14*D₀*E) := by linarith only [hcard₁]
  have hb₂ : ∑ ν ∈ R₂, ‖2 * c₂ ν * Complex.I * cR ν‖ ≤ 2 * exp (14*D₀*E) := by
    calc ∑ ν ∈ R₂, ‖2 * c₂ ν * Complex.I * cR ν‖ ≤ ∑ _ν ∈ R₂, (2:ℝ) := by
          refine sum_le_sum fun ν hν => ?_
          rw [norm_mul,norm_mul,norm_mul,hcR ν,Complex.norm_I,mul_one,mul_one,h2]
          linarith only [hc₂ ν hν]
      _ = 2 * (R₂.card : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ 2 * exp (14*D₀*E) := by linarith only [hcard₂]
  have hb₃ : ‖(-1 - Complex.I) * wave (c₀ + β₁ - β₂)‖ ≤ 2 := by
    rw [norm_mul,wave.norm,mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_one,Complex.norm_I]
    norm_num
  have hPS : PhaseSum m
      ((∑ ν ∈ R₁, ‖2 * c₁ ν * cR ν‖) + (∑ ν ∈ R₂, ‖2 * c₂ ν * Complex.I * cR ν‖) +
        ‖(-1 - Complex.I) * wave (c₀ + β₁ - β₂)‖)
      (fun z => (∑ ν ∈ R₁, 2 * c₁ ν * cR ν * χR ν z) +
        (∑ ν ∈ R₂, 2 * c₂ ν * Complex.I * cR ν * χR ν z) +
        (-1 - Complex.I) * wave (c₀ + β₁ - β₂) * χ₀ z) :=
    ((PhaseSum.sum R₁ (fun ν => ‖2 * c₁ ν * cR ν‖) (fun ν z => 2 * c₁ ν * cR ν * χR ν z)
      (fun ν _ => PhaseSum.single (hχR ν) (2 * c₁ ν * cR ν))).add
      (PhaseSum.sum R₂ (fun ν => ‖2 * c₂ ν * Complex.I * cR ν‖)
        (fun ν z => 2 * c₂ ν * Complex.I * cR ν * χR ν z)
        (fun ν _ => PhaseSum.single (hχR ν) (2 * c₂ ν * Complex.I * cR ν)))).add
      (PhaseSum.single hχ₀ ((-1 - Complex.I) * wave (c₀ + β₁ - β₂)))
  obtain ⟨N,c,χ,hL,hχ,hP⟩ := hPS
  refine ⟨N,c,χ,hL.trans (by linarith only [hb₁,hb₂,hb₃]),hχ,fun z => ?_⟩
  have s₁ : ∑ ν ∈ R₁, 2 * c₁ ν * cR ν * χR ν z =
      (∑ ν ∈ R₁, 2 * c₁ ν * wave (rowValue ν (g.X z))) *
        wave (c₀ + β₁ - β₂ + ∑ i, (a₁ i - a₂ i) * (z i : ℝ)) := by
    rw [sum_mul]
    refine sum_congr rfl fun ν _ => ?_
    rw [mul_assoc,← hwR ν z]
    ring
  have s₂ : ∑ ν ∈ R₂, 2 * c₂ ν * Complex.I * cR ν * χR ν z =
      (∑ ν ∈ R₂, 2 * c₂ ν * wave (rowValue ν (g.X z))) * Complex.I *
        wave (c₀ + β₁ - β₂ + ∑ i, (a₁ i - a₂ i) * (z i : ℝ)) := by
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun ν _ => ?_
    rw [mul_assoc,← hwR ν z]
    ring
  have hsum : ∑ j, c j * χ j z =
      ((∑ ν ∈ R₁, 2 * c₁ ν * wave (rowValue ν (g.X z)) - 1) +
        (∑ ν ∈ R₂, 2 * c₂ ν * wave (rowValue ν (g.X z)) - 1) * Complex.I) *
        wave (c₀ + β₁ - β₂ + ∑ i, (a₁ i - a₂ i) * (z i : ℝ)) := by
    rw [← hP z]
    show (∑ ν ∈ R₁, 2 * c₁ ν * cR ν * χR ν z) +
        (∑ ν ∈ R₂, 2 * c₂ ν * Complex.I * cR ν * χR ν z) +
        (-1 - Complex.I) * wave (c₀ + β₁ - β₂) * χ₀ z = _
    rw [s₁,s₂,mul_assoc (-1 - Complex.I),← hw₀ z]
    ring
  rw [hmain z,hsum,← sub_mul,norm_mul,wave.norm,mul_one]
  exact hQ (g.X z)

end DX

end FourTerm

module

public import FourTermBound.DVXMask
public import FourTermBound.DVXMesh
public import FourTermBound.DVXCellPhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
open Grid Matrix
namespace DX
open DG DG.Pairing DC DB CZ ShiftRoth
variable {J : Box} {b κ : ℝ} {nb nb' : ℕ} [NeZero nb] [NeZero nb']

/-- The kinds of a list of cells: for every cell all the anchors of its
list and all the points of its mesh. -/
def kindList (Y : Finset (Cell J b)) (L : Cell J b → Finset (Residue J × Residue J))
    (q : ℕ) (X : ℝ) : Finset (Kind J b) :=
  Y.biUnion fun A => ((L A) ×ˢ (meshSet A.d q (q*(2*(∑ j, A.m j)+1)) X)).image
    fun az => (⟨A,az.1.1,template J A.V A.m A.Q az.1.2 q az.2⟩ : Kind J b)

lemma mem_kindList {Y : Finset (Cell J b)} {L : Cell J b → Finset (Residue J × Residue J)}
    {q : ℕ} {X : ℝ} {A : Cell J b} (hA : A ∈ Y) {a : Residue J × Residue J}
    (ha : a ∈ L A) {z : Fin A.d → ℤ}
    (hz : z ∈ meshSet A.d q (q*(2*(∑ j, A.m j)+1)) X) :
    (⟨A,a.1,template J A.V A.m A.Q a.2 q z⟩ : Kind J b) ∈ kindList Y L q X :=
  mem_biUnion.mpr ⟨A,hA,mem_image.mpr ⟨(a,z),mem_product.mpr ⟨ha,hz⟩,rfl⟩⟩

/-- The number of kinds of a list of cells. -/
lemma kindList_card (Y : Finset (Cell J b))
    (L : Cell J b → Finset (Residue J × Residue J)) {q : ℕ} (hq : 0 < q) (X : ℝ)
    {N : ℝ} (hN : 0 ≤ N) (hL : ∀ A ∈ Y, ((L A).card:ℝ) ≤ N) (D₀ : ℕ)
    (hd : ∀ A ∈ Y, A.d ≤ D₀) :
    ((kindList Y L q X).card:ℝ) ≤
      (Y.card:ℝ) * (N * (2^D₀ * (X^2 * (2*(q:ℝ)+1)^D₀))) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hterm : ∀ A ∈ Y,
      ((((L A) ×ˢ (meshSet A.d q (q*(2*(∑ j, A.m j)+1)) X)).card : ℕ) : ℝ) ≤
        N * (2^D₀ * (X^2 * (2*(q:ℝ)+1)^D₀)) := by
    intro A hA
    rw [card_product,Nat.cast_mul]
    have h2 := mesh_count (d := A.d) q hq (q*(2*(∑ j, A.m j)+1)) X
    have h3 : (2:ℝ)^A.d * (X^2 * (2*(q:ℝ)+1)^A.d) ≤
        2^D₀ * (X^2 * (2*(q:ℝ)+1)^D₀) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (hd A hA))
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith only [hq']) (hd A hA)) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith only [hq']) _))
        (pow_nonneg (by norm_num) _)
    exact mul_le_mul (hL A hA) (h2.trans h3) (Nat.cast_nonneg _) hN
  have h1 : (kindList Y L q X).card ≤
      ∑ A ∈ Y, ((L A) ×ˢ (meshSet A.d q (q*(2*(∑ j, A.m j)+1)) X)).card :=
    card_biUnion_le.trans (sum_le_sum fun A _ => card_image_le)
  have h1' : ((kindList Y L q X).card:ℝ) ≤
      ∑ A ∈ Y, ((((L A) ×ˢ (meshSet A.d q (q*(2*(∑ j, A.m j)+1)) X)).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  refine h1'.trans ((sum_le_sum hterm).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

/-- The transform of the product of two functions at an additive
character, in terms of the coefficient of the pairing of the two
normalized functions. -/
lemma transform_scaled {f : Residue J → ℝ} {M c : ℝ} (hM : 0 < M) (hc : 0 ≤ c)
    (h : Residue J) {ξ : Residue J} {χ : CharG (Residue J)}
    (hχ : ∀ x, χ x = conj ((dual J).χ ξ x)) :
    transform (fun x => (f x - c) * f (x+h)) χ =
      (((M + c) * M : ℝ) : ℂ) * (dual J).coeff
        (fun x => (((f x - c)/(M + c) : ℝ) : ℂ) * ((f (x+h)/M : ℝ) : ℂ)) ξ := by
  have hM' : M ≠ 0 := hM.ne'
  have hMc : M + c ≠ 0 := (add_pos_of_pos_of_nonneg hM hc).ne'
  have hr : ∀ x, (f x - c) * f (x+h) =
      (M + c) * M * ((f x - c)/(M + c) * (f (x+h)/M)) := by
    intro x
    field_simp
  rw [transform_coeff (dual J) _ hχ,← coeff_smul]
  refine congrArg (fun g => (dual J).coeff g ξ) (funext fun x => ?_)
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (hr x)

/-- For all shifts outside a small share, every additive character that is
significant for the product `(f - c) f(. + h)`, and the trivial character,
is represented by the family of one finite list of kinds. -/
theorem kinds_resolve (hS : Sized J b κ nb) (hn : 0 < J.n) {f : Residue J → ℝ}
    {M c σ ρ r : ℝ} (hM : 0 < M) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hc : 0 ≤ c)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (q : ℕ) (hq : 0 < q)
    (hρ : DG.Model.sharpRank b * Mesh.slack b ≤ ρ)
    (hr : 4 * DG.Model.sharpRank b / (q:ℝ) + 16/(nb:ℝ) + 16/(nb':ℝ) ≤ r) :
    ∃ S : Finset (Kind J b),
      (S.card:ℝ) ≤ 2 * (cellSteps b:ℝ) * (2/(σ/(2*(cellSteps b:ℝ)^2))^2 *
        (2^⌊DG.Model.sharpRank b⌋₊ * ((2/(σ/(2*(cellSteps b:ℝ)^2))^2)^2 *
          (2*(q:ℝ)+1)^⌊DG.Model.sharpRank b⌋₊))) ∧
      Most (exp (-(b^40)/2) * (16/σ^2)^4) (fun h => ∀ χ : CharG (Residue J),
        σ * ((M + c) * M) < ‖transform (fun x => (f x - c) * f (x+h)) χ‖ ∨ χ = 1 →
          (kindFamily hS nb' S).Represents h ρ r χ) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hcs : (0:ℝ) < cellSteps b := Nat.cast_pos.mpr (cellSteps_pos b)
  have hτ : 0 < σ/(2*(cellSteps b:ℝ)^2) :=
    div_pos hσ0 (mul_pos (by norm_num) (pow_pos hcs 2))
  have hτ2 : 0 < (σ/(2*(cellSteps b:ℝ)^2))^2 := pow_pos hτ 2
  have hMc : 0 < M + c := add_pos_of_pos_of_nonneg hM hc
  have hW : ∀ y, |(f y - c)/(M + c)| ≤ 1 := by
    intro y
    rw [abs_div,abs_of_pos hMc,div_le_one hMc,abs_le]
    exact ⟨by linarith only [(hf y).1,hM,hc],by linarith only [(hf y).2,hc]⟩
  have hI : ∀ y, |f y / M| ≤ 1 := by
    intro y
    rw [abs_div,abs_of_pos hM,div_le_one hM,abs_of_nonneg (hf y).1]
    exact (hf y).2
  have hρ0 : 0 ≤ ρ :=
    (mul_nonneg (sharpRank_nonneg b) (Mesh.slack_pos b).le).trans hρ
  have hr0 : 0 ≤ r := by
    have h1 : 0 ≤ 4 * DG.Model.sharpRank b / (q:ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (sharpRank_nonneg b)) hq'.le
    have h2 : (0:ℝ) ≤ 16/(nb:ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
    have h3 : (0:ℝ) ≤ 16/(nb':ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
    linarith only [h1,h2,h3,hr]
  obtain ⟨Y,hY,hmost⟩ := cell_phase_listed hS.big hn hS.dims hW hI hσ0 hσ1
  choose L hL hT using fun A : Cell J b => cell_templates A hI hτ q hq
  refine ⟨kindList Y L q (2/(σ/(2*(cellSteps b:ℝ)^2))^2),?_,
    hmost.weaken fun h hh χ hχ => ?_⟩
  · have hc1 := kindList_card Y L hq (2/(σ/(2*(cellSteps b:ℝ)^2))^2)
      (div_nonneg (by norm_num) hτ2.le)
      (fun A _ => (le_div_iff₀ hτ2).mpr (hL A)) ⌊DG.Model.sharpRank b⌋₊
      (fun A _ => Nat.le_floor A.small)
    refine hc1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hY) ?_)
    have hx : (0:ℝ) ≤ 2/(σ/(2*(cellSteps b:ℝ)^2))^2 := div_nonneg (by norm_num) hτ2.le
    exact mul_nonneg hx (mul_nonneg (pow_nonneg (by norm_num) _)
      (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith only [hq']) _)))
  · rcases hχ with hsig | rfl
    · obtain ⟨ξ,hξ⟩ := char_conj (dual J) χ
      rw [transform_scaled hM hc h hξ,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hMc hM).le,mul_comm] at hsig
      have hsig' := lt_of_mul_lt_mul_left hsig (mul_pos hMc hM).le
      obtain ⟨A,hA,hτA⟩ := hh ξ hsig'
      obtain ⟨a,ha,l,hl,hstep,z,hz,htemp⟩ := hT A h ξ hτA
      have h4 : 2*(2*(A.d:ℝ)/(q:ℝ)) ≤ 4 * DG.Model.sharpRank b / (q:ℝ) := by
        rw [show 2*(2*(A.d:ℝ)/(q:ℝ)) = 4*(A.d:ℝ)/(q:ℝ) by ring,div_eq_mul_inv,
          div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith only [A.small])
          (inv_nonneg.mpr hq'.le)
      exact kind_represents hS _ (mem_kindList hA ha hz) h l hl hstep ξ
        (wave (quadLift A.Q l)) (wave.norm _) htemp
        ((mul_le_mul_of_nonneg_right A.small (Mesh.slack_pos b).le).trans hρ)
        (by linarith only [h4,hr]) χ hξ
    · exact kind_trivial hS _ h hρ0 hr0

end DX
end FourTerm

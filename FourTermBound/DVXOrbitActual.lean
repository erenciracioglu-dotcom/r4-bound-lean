module

public import FourTermBound.DVXRightActual
public import FourTermBound.DVXFormReindex
public import FourTermBound.DVFormExtension

@[expose] public section

/-!
# An orbit in the index variables as a factor in the coordinates of the point

Written by Claude (step C7 for `SampleContacts`, part a4 of the plan in the
work log). The left piece of the reassembled product is an orbit in the
index variables of a point of the block (kept indices and frozen offsets).
The raw form of statement 4 wants one of Astra's factors in real variables
that are the coordinates of the point up to a renumbering and fixed scales.
Three steps: an orbit is a real polynomial, so the division by the step in
the kept directions can be put into its coefficients (`orbit_unweight`);
the shift by the base of the block is a substitution with whole-number
coefficients (`actual_orbit`); and Astra's `to_factor` with `reindexFactor`
gives the factor in the new variables (`actual_factor`).
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.Groups DI.Sample

variable {n m m' d k N : ℕ}

/-- An affine function of `x`, as an affine function of the weighted
variables `s ^ e i * x i`. -/
lemma affine_unweight {f : Pt n → ℝ} (hf : FourTerm.Affine f) {s : ℝ} (hs : s ≠ 0)
    (e : Fin n → ℕ) :
    ∃ f' : Pt n → ℝ, FourTerm.Affine f' ∧
      ∀ x Xw : Pt n, (∀ i, (Xw i : ℝ) = s ^ e i * (x i : ℝ)) → f' Xw = f x := by
  obtain ⟨b,a,rfl⟩ := hf
  refine ⟨form b (fun i => a i / s ^ e i),⟨b,_,rfl⟩,fun x Xw h => ?_⟩
  simp only [form]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : s ^ e i ≠ 0 := pow_ne_zero _ hs
  rw [h i]
  calc a i / s ^ e i * (s ^ e i * (x i : ℝ))
      = a i * (s ^ e i / s ^ e i) * (x i : ℝ) := by ring
    _ = a i * (x i : ℝ) := by rw [div_self hp,mul_one]

/-- A quadratic function of `x`, as a quadratic function of the weighted
variables `s ^ e i * x i`. -/
lemma quadratic_unweight {f : Pt n → ℝ} (hf : Quadratic f) {s : ℝ} (hs : s ≠ 0)
    (e : Fin n → ℕ) :
    ∃ f' : Pt n → ℝ, Quadratic f' ∧
      ∀ x Xw : Pt n, (∀ i, (Xw i : ℝ) = s ^ e i * (x i : ℝ)) → f' Xw = f x := by
  obtain ⟨Q,hQ⟩ := hf
  refine ⟨fun Xw => Quad.eval ⟨Q.c,fun i => Q.l i / s ^ e i,
      fun i j => Q.q i j / (s ^ e i * s ^ e j)⟩ Xw,⟨_,fun _ => rfl⟩,fun x Xw h => ?_⟩
  rw [← hQ x]
  have e1 : ∑ i, Q.l i / s ^ e i * (Xw i : ℝ) = ∑ i, Q.l i * (x i : ℝ) :=
    Finset.sum_congr rfl fun i _ => by
      have hp : s ^ e i ≠ 0 := pow_ne_zero _ hs
      rw [h i]
      calc Q.l i / s ^ e i * (s ^ e i * (x i : ℝ))
          = Q.l i * (s ^ e i / s ^ e i) * (x i : ℝ) := by ring
        _ = Q.l i * (x i : ℝ) := by rw [div_self hp,mul_one]
  have e2 : ∑ i, ∑ j, Q.q i j / (s ^ e i * s ^ e j) * (Xw i : ℝ) * (Xw j : ℝ) =
      ∑ i, ∑ j, Q.q i j * (x i : ℝ) * (x j : ℝ) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      have hp : s ^ e i * s ^ e j ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hs)
      rw [h i,h j]
      calc Q.q i j / (s ^ e i * s ^ e j) * (s ^ e i * (x i : ℝ)) * (s ^ e j * (x j : ℝ))
          = Q.q i j * ((s ^ e i * s ^ e j) / (s ^ e i * s ^ e j)) * (x i : ℝ) * (x j : ℝ) := by
            ring
        _ = Q.q i j * (x i : ℝ) * (x j : ℝ) := by rw [div_self hp,mul_one]
  show Q.c + (∑ i, Q.l i / s ^ e i * (Xw i : ℝ)) +
      ∑ i, ∑ j, Q.q i j / (s ^ e i * s ^ e j) * (Xw i : ℝ) * (Xw j : ℝ) =
    Q.c + (∑ i, Q.l i * (x i : ℝ)) + ∑ i, ∑ j, Q.q i j * (x i : ℝ) * (x j : ℝ)
  rw [e1,e2]

/-- An orbit in `x`, as an orbit in the weighted variables `s ^ e i * x i`. -/
theorem orbit_unweight (Lo : Orbit n d k) {s : ℝ} (hs : s ≠ 0) (e : Fin n → ℕ) :
    ∃ Lw : Orbit n d k, ∀ x Xw : Pt n, (∀ i, (Xw i : ℝ) = s ^ e i * (x i : ℝ)) →
      DH.pointAt Lw Xw = DH.pointAt Lo x := by
  choose fX hXa hXe using fun j => affine_unweight (Lo.aff j) hs e
  choose fZ hZq hZe using fun j => quadratic_unweight (Lo.quad j) hs e
  refine ⟨⟨fun Xw j => fX j Xw,fun Xw j => fZ j Xw,hXa,hZq⟩,fun x Xw h => ?_⟩
  exact Prod.ext (funext fun j => hXe j x Xw h) (funext fun j => hZe j x Xw h)

/-- The coordinates of a point measured from the base of the block, in the
order kept then frozen. -/
def baseShift (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (y : Pt N) : Pt (m + m') :=
  fun i => y (σ i) - V.base (σ i)

lemma baseShift_affine (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (i : Fin (m + m')) :
    FourTerm.Affine (fun y : Pt N => ((baseShift V σ y i : ℤ) : ℝ)) := by
  have e : (fun y : Pt N => ((baseShift V σ y i : ℤ) : ℝ)) =
      fun y => ((y (σ i) : ℤ) : ℝ) - ((V.base (σ i) : ℤ) : ℝ) := by
    funext y
    show ((y (σ i) - V.base (σ i) : ℤ) : ℝ) = _
    rw [Int.cast_sub]
  rw [e]
  exact (FourTerm.Affine.coord (σ i)).sub (FourTerm.Affine.const _)

/-- An orbit in the index variables, as an orbit in the coordinates of the
point, on the support of the block. -/
theorem actual_orbit (V : Progressions N) (σ : Fin (m + m') ≃ Fin N)
    (Lo : Orbit (m + m') d k) :
    ∃ La : Orbit N d k, ∀ y ∈ V.support,
      DH.pointAt La y = DH.pointAt Lo (indexVar V σ y) := by
  have hs : ((V.step : ℤ) : ℝ) ≠ 0 := by exact_mod_cast V.positive.ne'
  obtain ⟨Lw,hw⟩ := orbit_unweight Lo hs (keptWeight m m')
  refine ⟨⟨fun y => Lw.X (baseShift V σ y),fun y => Lw.Z (baseShift V σ y),
    fun j => (Lw.aff j).substitute (φ := baseShift V σ) (baseShift_affine V σ),
    fun j => (Lw.quad j).substitute (φ := baseShift V σ) (baseShift_affine V σ)⟩,
    fun y hy => ?_⟩
  refine hw (indexVar V σ y) (baseShift V σ y) fun i => ?_
  have h1 : baseShift V σ y i =
      (V.step:ℤ) ^ keptWeight m m' i * indexVar V σ y i :=
    (congrFun (weighted_index V σ hy) i).symm
  rw [h1,Int.cast_mul,Int.cast_pow]

/-- An orbit in the index variables, as one of Astra's factors in real
variables `X` that give the coordinates of the point by `y i = lam i * X (τ i)`. -/
theorem actual_factor (V : Progressions N) (σ : Fin (m + m') ≃ Fin N)
    (Lo : Orbit (m + m') d k) {a : ℕ} (τ : Fin N ≃ Fin a) (lam : Vec N) :
    ∃ El : DS.Factor a d k, ∀ y ∈ V.support, ∀ X : Vec a,
      (∀ i, (y i : ℝ) = lam i * X (τ i)) →
        El.eval X = DH.pointAt Lo (indexVar V σ y) := by
  obtain ⟨La,hLa⟩ := actual_orbit V σ Lo
  obtain ⟨E₀,hE⟩ := DH.to_factor La
  refine ⟨reindexFactor E₀ τ lam,fun y hy X h => ?_⟩
  rw [reindexFactor_eval,← hLa y hy,← hE y]
  congr 1
  funext i
  exact (h i).symm

end DX
end FourTerm

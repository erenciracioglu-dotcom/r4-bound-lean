module

public import FourTermBound.DVDGCube
public import FourTermBound.DVDGCharacters
public import FourTermBound.DVDCCyclic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DX
open DG DG.Pairing DC

section General
variable {G G' : Type} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']

/-- Sums through an additive map onto `G`: all fibres have the same size. -/
lemma sum_through {E : Type} [AddCommMonoid E] (T : G' →+ G)
    (hT : Function.Surjective T) (F : G → E) :
    Fintype.card G • ∑ x, F (T x) = Fintype.card G' • ∑ y, F y := by
  have h1 (y : G) : (∑ x, F (T x + y)) = ∑ x, F (T x) := by
    obtain ⟨y',rfl⟩ := hT y
    have he (x : G') : T x + T y' = T (x + y') := (map_add T x y').symm
    simp only [he]
    exact Equiv.sum_comp (Equiv.addRight y') (fun x => F (T x))
  have h2 (x : G') : (∑ y, F (T x + y)) = ∑ y, F y :=
    Equiv.sum_comp (Equiv.addLeft (T x)) F
  calc Fintype.card G • ∑ x, F (T x)
      = ∑ _y : G, ∑ x, F (T x) := by rw [sum_const,card_univ]
    _ = ∑ y : G, ∑ x, F (T x + y) := sum_congr rfl (fun y _ => (h1 y).symm)
    _ = ∑ x : G', ∑ y, F (T x + y) := sum_comm
    _ = ∑ _x : G', ∑ y, F y := sum_congr rfl (fun x _ => h2 x)
    _ = Fintype.card G' • ∑ y, F y := by rw [sum_const,card_univ]

lemma avg_through (T : G' →+ G) (hT : Function.Surjective T) (F : G → ℝ) :
    avg univ (fun x => F (T x)) = avg univ F := by
  have h := sum_through T hT F
  simp only [nsmul_eq_mul] at h
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hG' : (0:ℝ) < Fintype.card G' := by exact_mod_cast Fintype.card_pos
  rw [avg,avg,card_univ,card_univ,div_eq_div_iff hG'.ne' hG.ne']
  linarith only [h]

lemma cavg_through (T : G' →+ G) (hT : Function.Surjective T) (F : G → ℂ) :
    cavg univ (fun x => F (T x)) = cavg univ F := by
  have h := sum_through T hT F
  simp only [nsmul_eq_mul] at h
  have hG : ((Fintype.card G:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α:=G)).ne'
  have hG' : ((Fintype.card G':ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α:=G')).ne'
  rw [cavg,cavg,card_univ,card_univ,div_eq_div_iff hG' hG,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  linear_combination h

/-- The Fourier fourth moment is the square mean of the self correlation. -/
lemma fourth (C : Pairing G) (g : G → ℂ) :
    (∑ ξ, ‖C.coeff g ξ‖^4) = power (corr g g) := by
  rw [C.parseval]
  apply sum_congr rfl
  intro ξ _
  rw [C.transform_corr,norm_mul,RCLike.norm_conj]
  ring

/-- The cube does not depend on the chosen system of characters. -/
lemma cube_free (C : Pairing G) (f : G → ℂ) :
    C.cube f = avg univ fun h => power (corr (diff f h) (diff f h)) :=
  avg.congr fun _ _ => fourth C _

/-- The cube of a function read through an additive map onto its group. -/
theorem cube_through (C' : Pairing G') (C : Pairing G) (T : G' →+ G)
    (hT : Function.Surjective T) (f : G → ℂ) :
    C'.cube (fun x => f (T x)) = C.cube f := by
  rw [cube_free,cube_free]
  have hd (h x : G') : diff (fun x => f (T x)) h x = diff f (T h) (T x) := by
    simp only [diff,map_add]
  have hc (h u : G') : corr (diff (fun x => f (T x)) h) (diff (fun x => f (T x)) h) u =
      corr (diff f (T h)) (diff f (T h)) (T u) := by
    unfold corr
    simp only [hd,map_add]
    exact cavg_through T hT (fun x => diff f (T h) (x + T u) * conj (diff f (T h) x))
  have hp (h : G') : power (corr (diff (fun x => f (T x)) h) (diff (fun x => f (T x)) h)) =
      power (corr (diff f (T h)) (diff f (T h))) := by
    unfold power
    simp only [hc]
    exact avg_through T hT (fun y => ‖corr (diff f (T h)) (diff f (T h)) y‖^2)
  simp only [hp]
  exact avg_through T hT (fun h => power (corr (diff f h) (diff f h)))

end General

variable {J : Box}

/-- Coordinatewise reduction from the padded group to the cyclic group. -/
def lower (J : Box) : Padded J →+ Residue J where
  toFun x i := ZMod.castHom (dvd_mul_left (J.H i) 4) (ZMod (J.H i)) (x i)
  map_zero' := by ext i; simp
  map_add' := by intros; ext i; simp

lemma lower_pad (J : Box) (x : Pt J.n) : lower J (pad J x) = project J x := by
  funext i
  change ZMod.castHom (dvd_mul_left (J.H i) 4) (ZMod (J.H i)) ((x i:ℤ) : ZMod (4*J.H i)) =
    ((x i:ℤ) : ZMod (J.H i))
  exact map_intCast _ _

lemma lower_onto (J : Box) : Function.Surjective (lower J) := fun y =>
  ⟨pad J (read J y),(lower_pad J _).trans (project_read y)⟩

/-- The cyclic cube of a function is the padded cube of its periodic copy. -/
theorem cube_lower (J : Box) (f : Residue J → ℂ) :
    (pairing J).cube (fun z => f (lower J z)) = (dual J).cube f :=
  cube_through _ _ (lower J) (lower_onto J) f

end DX
end FourTerm

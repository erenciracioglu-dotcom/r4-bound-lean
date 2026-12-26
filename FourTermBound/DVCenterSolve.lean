module

public import FourTermBound.DVMonoOrbit
public import FourTermBound.DVRowFractions

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

open Signal.Selection DJ
variable {L B : ℝ} {H₀ : AddSubgroup (Vec k)} {S₀ : DK.Frame k}
  {K₀ : Vec d →ₗ[ℝ] Vec d} {Y : Pt n → Vec k} {X : Line n d}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k}

def ambient (X : Line n d) (S₀ : DK.Frame k) (hY : Pure Y) : Orbit n d k :=
  monoOrbit X _ (hY.through (inverse S₀))

def remaining (X : Line n d) (P : DI.Sample.Path n m) (K₀ : Vec d →ₗ[ℝ] Vec d)
    (a : Line m d) : Line m d :=
  X.comp (motion P.1) + K₀.toAddMonoidHom.comp a

lemma fast_ambient (hY : Pure Y) (a : Line J.n d) (y : Pt J.n) :
    fast (ambient X S₀ hY) P K₀ a y =
      (remaining X P K₀ a y,inverse S₀ (Y (motion P.1 y))) := by
  simp only [fast,ambient,principal.mono,map_zero,sub_zero]
  rfl

lemma from_equations {x e u r c : Vec k}
    (he : ∀ z, S₀.space.mem z → z ∈ H₀)
    (ha : ∀ i, i ∉ S₀.free → rowValue (S₀.M i) (x-c) = e i + u i + r i) :
    inverse S₀ e + inverse S₀ u + inverse S₀ r + c - x ∈ H₀ := by
  apply he
  rw [show inverse S₀ e + inverse S₀ u + inverse S₀ r + c - x =
    inverse S₀ e + inverse S₀ u + inverse S₀ r - (x-c) by abel]
  apply (S₀.mem _).mpr
  intro i hi
  have h := ha i hi
  have hh (p : Pt k) (x y : Vec k) :
      rowValue p (x-y) = rowValue p x - rowValue p y := by
    simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [hh,char_add,char_add,solves,solves,solves,h,sub_self]

lemma mono_rational {U : Line m d} {V : Pt m → Vec k} (hv : Pure V)
    (hu : Fractions q U) (hz : Fractions q V) :
    Nonempty (RationalPart q (monoOrbit U V hv)) := by
  obtain ⟨X,hX,hx⟩ := hu
  obtain ⟨Z,hZ,hz⟩ := hz
  exact ⟨⟨X,Z,fun y => Prod.ext (hX y) (hZ y),fun l x y e => ⟨hx l x y e,hz l x y e⟩⟩⟩

end DH
end FourTerm

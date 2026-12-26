module

public import FourTermBound.DVPartnerResidual
public import FourTermBound.DVLowAction
public import FourTermBound.DVSlowAt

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

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}

/-- Fast vectors are described by the projection U, its section, and
the target kernel. The frame M₀ cuts out U on its nonfree rows. -/
def inPlane (M₀ : DK.Frame f) (T : Vec f →ₗ[ℝ] Vec d) (K₀ : Vec d →ₗ[ℝ] Vec d)
    (x : Twin d f) : Prop :=
  M₀.space.mem x.2 ∧ ∃ a, x.1 = T x.2 + K₀ a

structure Geometry (L : ℝ) (G : Law d k) (W : Law f k) (S₀ : DK.Frame k)
    (M₀ : DK.Frame f) (T : Vec f →ₗ[ℝ] Vec d) (K₀ : Vec d →ₗ[ℝ] Vec d) : Prop where
  level : 1 ≤ L
  dim : (k:ℝ) ≤ L
  count : (f:ℝ) ≤ L
  good : S₀.good L
  plane : M₀.good L
  target : LowLaw G L
  partner : LowLaw W L
  sectionMap : LowMap L T
  param : Param K₀ L
  null : ∀ x y, inPlane M₀ T K₀ x → inPlane M₀ T K₀ y →
    ∀ i, i ∉ S₀.free → joint S₀ G W x y i = 0

variable (C : Geometry L G W S₀ M₀ T K₀)

lemma inPlane.lift {v : Vec f} (h : M₀.space.mem v) :
    inPlane M₀ T K₀ (T v,v) := ⟨h,0,by simp⟩

lemma inPlane.kernel (a : Vec d) : inPlane M₀ T K₀ (K₀ a,0) :=
  ⟨fun _ => by simp [rowValue],a,by simp⟩

include C in
lemma Geometry.kernel {x : Twin d f} (a : Vec d) (h : inPlane M₀ T K₀ x) :
    S₀.space.mem (G.cross (K₀ a) x.1) := by
  apply (S₀.mem _).mpr
  intro i hi
  have he := C.null (K₀ a,0) x (inPlane.kernel (M₀:=M₀) (T:=T) (K₀:=K₀) a) h i hi
  have hx : W.cross 0 x.2 = 0 := by rw [Signal.cross_reverse,Law.cross_zero,neg_zero]
  change (rowsMap S₀ (G.cross (K₀ a) x.1) + W.cross 0 x.2) i = 0 at he
  rw [hx,add_zero] at he
  exact he

include C in
lemma Geometry.iso (a b : Vec d) : S₀.space.mem (G.cross (K₀ a) (K₀ b)) :=
  C.kernel (x:=(K₀ b,0)) a (inPlane.kernel (M₀:=M₀) (T:=T) (K₀:=K₀) b)

include C in
lemma Geometry.commutes {v : Vec f} (a : Vec d) (h : M₀.space.mem v) :
    S₀.space.mem (G.cross (K₀ a) (T v)) := C.kernel (x:=(T v,v)) a (inPlane.lift (M₀:=M₀) (T:=T) (K₀:=K₀) h)

end DH
end FourTerm

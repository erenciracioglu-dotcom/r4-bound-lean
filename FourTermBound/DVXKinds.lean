module

public import FourTermBound.DVXType
public import FourTermBound.DVXJoin
public import FourTermBound.DVXChar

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
open DG DG.Pairing DC DB ShiftRoth
variable {J : Box} {b κ : ℝ} {nb nb' : ℕ} [NeZero nb] [NeZero nb']

/-- A kind of pieces: a cell, an anchor shift and a left polynomial. -/
structure Kind (J : Box) (b : ℝ) where
  A : Cell J b
  h₀ : Residue J
  R : _root_.FourTerm.Quad A.d

/-- The size conditions under which the pieces of every kind exist. -/
structure Sized (J : Box) (b κ : ℝ) (nb : ℕ) : Prop where
  big : (10:ℝ)^600 ≤ b
  dims : (J.n:ℝ) ≤ b
  kap : 0 ≤ κ
  tents : (nb:ℝ) ≤ exp κ

/-- The left pieces chosen for a kind. -/
def kindPieces (hS : Sized J b κ nb) (k : Kind J b) :
    Pieces k.A nb (exp (4*b^185+κ)) :=
  Classical.choose (k.A.pieces hS.big hS.dims nb k.R hS.kap hS.tents)

lemma kindPieces_R (hS : Sized J b κ nb) (k : Kind J b) : (kindPieces hS k).R = k.R :=
  Classical.choose_spec (k.A.pieces hS.big hS.dims nb k.R hS.kap hS.tents)

/-- The family of all the kinds of a finite list, with the trivial piece. -/
def kindFamily (hS : Sized J b κ nb) (n' : ℕ) (S : Finset (Kind J b)) :
    Family (Residue J) (Option ({k // k ∈ S} × (ZMod nb × ZMod n' × Padded J))) :=
  joinFamily fun θ : {k // k ∈ S} => (kindPieces hS θ.1).typeFamily n' θ.1.h₀

/-- A character with a template identity for a kind of the list is
represented by the family, at every shift that differs from the anchor of
the kind by a step of twice the box. -/
theorem kind_represents (hS : Sized J b κ nb) (S : Finset (Kind J b)) {k : Kind J b}
    (hk : k ∈ S) (h : Residue J) (l : Pt k.A.d) (hl : l ∈ Progression.box k.A.m 2)
    (hstep : step J k.A.V l = h - k.h₀) (ξ : Residue J) (κ₀ : ℂ) (hκ : ‖κ₀‖ = 1)
    {ε ρ r : ℝ}
    (htemp : ∀ v ∈ Progression.box k.A.m 1, ‖(dual J).χ ξ (step J k.A.V v) -
      κ₀ * wave (k.R.eval v) * wave ((negQuad k.A.Q).eval (v + l))‖ ≤ ε)
    (hρ : (k.A.d:ℝ) * Mesh.slack b ≤ ρ) (hr : 2*ε + 16/(nb:ℝ) + 16/(nb':ℝ) ≤ r)
    (χ : CharG (Residue J)) (hχ : ∀ x, χ x = conj ((dual J).χ ξ x)) :
    (kindFamily hS nb' S).Represents h ρ r χ := by
  have hR := kindPieces_R hS k
  have htemp' : ∀ v ∈ Progression.box k.A.m 1, ‖(dual J).χ ξ (step J k.A.V v) -
      κ₀ * wave ((kindPieces hS k).R.eval v) *
        wave ((negQuad k.A.Q).eval (v + l))‖ ≤ ε := by
    rw [hR]
    exact htemp
  unfold Family.Represents
  refine ⟨pick (⟨k,hk⟩ : {k // k ∈ S})
      (fun _ => 1 / ((Progression.box k.A.m (1+Mesh.slack b)).card : ℝ)),
    pickq (⟨k,hk⟩ : {k // k ∈ S}) ((kindPieces hS k).typeq nb' k.h₀ h),
    join_fit (fun θ : {k // k ∈ S} => (kindPieces hS θ.1).typeFamily nb' θ.1.h₀) ⟨k,hk⟩
      ((kindPieces hS k).type_fit k.h₀ h l hl hstep hρ),?_⟩
  exact join_near (P := fun x y => ‖χ x - χ y‖ ≤ r) fun p x y hx hy => by
    rw [char_near hχ]
    exact ((kindPieces hS k).type_near k.h₀ h l hl hstep ξ κ₀ hκ htemp' p x y hx hy).trans hr

/-- The trivial character is represented by the trivial piece. -/
theorem kind_trivial (hS : Sized J b κ nb) (S : Finset (Kind J b)) (h : Residue J)
    {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    (kindFamily hS nb' S).Represents h ρ r 1 := by
  unfold Family.Represents
  refine ⟨unit0,fun o _ => unit0 o,
    join_unit (fun θ : {k // k ∈ S} => (kindPieces hS θ.1).typeFamily nb' θ.1.h₀) h hρ,
    fun i x y _ _ => ?_⟩
  rw [_root_.one_apply,_root_.one_apply,sub_self,norm_zero]
  exact hr

/-- The cost of the family. -/
theorem kind_cost (hS : Sized J b κ nb) (S : Finset (Kind J b)) :
    (kindFamily hS nb' S).cost ≤
      1 + (S.card:ℝ) * ((nb:ℝ) * (nb':ℝ) * exp (cellGap b)) := by
  unfold kindFamily
  rw [join_cost]
  have h1 : ∑ θ : {k // k ∈ S}, ((kindPieces hS θ.1).typeFamily nb' θ.1.h₀).cost ≤
      ∑ _θ : {k // k ∈ S}, (nb:ℝ) * (nb':ℝ) * exp (cellGap b) :=
    sum_le_sum fun θ _ => (kindPieces hS θ.1).type_cost θ.1.h₀
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h1
  linarith only [h1]

omit [NeZero nb'] in
/-- The right pieces of the family have values in `[0,1]`. -/
theorem kind_right (hS : Sized J b κ nb) (S : Finset (Kind J b))
    (o : Option ({k // k ∈ S} × (ZMod nb × ZMod nb' × Padded J))) :
    Capped ((kindFamily hS nb' S).right o) 1 := by
  cases o with
  | none => exact ⟨fun _ => zero_le_one,fun _ => le_rfl⟩
  | some p => exact (kindPieces hS p.1.1).type_right p.1.1.h₀ p.2

omit [NeZero nb'] in
/-- Every left piece of the family is a tested function read at the
representative. -/
theorem kind_left (hS : Sized J b κ nb) (S : Finset (Kind J b))
    (o : Option ({k // k ∈ S} × (ZMod nb × ZMod nb' × Padded J))) :
    ∃ g : Pt J.n → ℝ,
      Tested J.n g (2*(⌊DG.Model.sharpRank b⌋₊ + J.n)) 1
        (exp (4*b^185+κ)) (exp (4*b^185+κ)) ∧
      ∀ y, (kindFamily hS nb' S).left o y = g (read J y) := by
  cases o with
  | none =>
    exact ⟨fun _ => 1,(Tested.one J.n _).mono (Nat.zero_le _) (Nat.zero_le _)
      (exp_pos _).le,fun _ => rfl⟩
  | some p =>
    have hd : p.1.1.A.d ≤ ⌊DG.Model.sharpRank b⌋₊ := Nat.le_floor p.1.1.A.small
    exact ⟨fun x => (kindPieces hS p.1.1).f p.2.1 (x + sect J p.2.2.2),
      (((kindPieces hS p.1.1).tested p.2.1).shift (sect J p.2.2.2)).mono (by omega)
        le_rfl le_rfl,fun _ => rfl⟩

end DX
end FourTerm

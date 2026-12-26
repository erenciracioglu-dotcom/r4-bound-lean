module

public import FourTermBound.DVXSliceLift
public import FourTermBound.DVPieceFits
public import FourTermBound.DVLinearPhase

@[expose] public section

/-!
# A piece of a lifted part, pulled back to the kept indices

Written by Claude (step C6 for `SampleContacts`; DS section 4, formula (7):
"One further part gives ... These auxiliary parts need not have a common
point"). The models for the actual sampling rule give a large mean on a
piece of a plan on the lifted part of a slice. Such a piece has one point
in each frozen direction, so it is itself the lift of a progression of kept
indices (`pullPiece`, `piece_lift`), and that progression is a slice of the
box of the kept indices. Hence a large mean of a phase on the piece is a
strong phase on the box of the kept indices in the sense of Astra's
`Phase.Strong` (`piece_strong`), which is what `Phase.parts` takes.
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

variable {m m' : ℕ} {I : Box}

lemma progressions_ext {n : ℕ} {A₁ A₂ : Progressions n} (hs : A₁.step = A₂.step)
    (hb : A₁.base = A₂.base) (hl : A₁.len = A₂.len) : A₁ = A₂ := by
  cases A₁
  cases A₂
  simp only at hs hb hl
  subst hs hb hl
  rfl

section pull
variable (V : Progressions I.n) (σ : Fin (m + m') ≃ Fin I.n) (o : Progressions m) (w : Pt m')
  {q M : ℕ} (Q : Parts.Plan (liftPart V σ o w) q M)

lemma lift_len_kept (j : Fin m) :
    (liftPart V σ o w).len (σ (Fin.castAdd m' j)) = o.len j := by
  show Fin.append o.len (fun _ : Fin m' => (1:ℕ)) (σ.symm (σ (Fin.castAdd m' j))) = o.len j
  rw [Equiv.symm_apply_apply,Fin.append_left]

lemma lift_len_frozen (j : Fin m') :
    (liftPart V σ o w).len (σ (Fin.natAdd m j)) = 1 := by
  show Fin.append o.len (fun _ : Fin m' => (1:ℕ)) (σ.symm (σ (Fin.natAdd m j))) = 1
  rw [Equiv.symm_apply_apply,Fin.append_right]

/-- In a frozen direction a piece starts at the only point and has one point. -/
lemma frozen_start {x : Fin I.n → ℕ} (hx : x ∈ Q.starts) (j : Fin m') :
    x (σ (Fin.natAdd m j)) = 0 ∧ (Q.group (σ (Fin.natAdd m j))).len = 1 := by
  have h := lt_of_lt_of_eq ((Q.group (σ (Fin.natAdd m j))).last _ (Q.at_start hx _))
    (lift_len_frozen V σ o w j)
  have h0 := Nat.add_eq_zero_iff.mp (Nat.lt_one_iff.mp h)
  have hp := (Q.group (σ (Fin.natAdd m j))).positive
  refine ⟨h0.1,?_⟩
  rcases Nat.mul_eq_zero.mp h0.2 with h4 | h4
  · exact absurd h4 Q.step.ne'
  · omega

/-- The progression of kept indices under a piece of a plan on a lifted part. -/
def pullPiece (x : Fin I.n → ℕ) : Progressions m where
  step := o.step * q
  positive := Nat.mul_pos o.positive Q.step
  base j := o.base j + o.step * (x (σ (Fin.castAdd m' j)) : ℤ)
  len j := (Q.group (σ (Fin.castAdd m' j))).len
  nonempty j := (Q.group (σ (Fin.castAdd m' j))).positive

/-- A piece of a plan on a lifted part is the lift of its pull-back. -/
lemma piece_lift {x : Fin I.n → ℕ} (hx : x ∈ Q.starts) :
    Q.piece x = liftPart V σ (pullPiece V σ o w Q x) w := by
  apply progressions_ext
  · show V.step * o.step * q = V.step * (o.step * q)
    exact Nat.mul_assoc _ _ _
  · funext i
    obtain ⟨t,rfl⟩ := σ.surjective i
    show Fin.append ((Groups.head (restrict V σ)).point o.base) w (σ.symm (σ t)) +
        ((V.step * o.step : ℕ) : ℤ) * (x (σ t) : ℤ) =
      Fin.append ((Groups.head (restrict V σ)).point (pullPiece V σ o w Q x).base) w
        (σ.symm (σ t))
    rw [Equiv.symm_apply_apply]
    cases t using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      show V.base (σ (Fin.castAdd m' j)) + (V.step : ℤ) * o.base j +
          ((V.step * o.step : ℕ) : ℤ) * (x (σ (Fin.castAdd m' j)) : ℤ) =
        V.base (σ (Fin.castAdd m' j)) +
          (V.step : ℤ) * (o.base j + (o.step : ℤ) * (x (σ (Fin.castAdd m' j)) : ℤ))
      push_cast
      ring
    | right j =>
      simp only [Fin.append_right]
      rw [(frozen_start V σ o w Q hx j).1]
      simp
  · funext i
    obtain ⟨t,rfl⟩ := σ.surjective i
    show (Q.group (σ t)).len =
      Fin.append (pullPiece V σ o w Q x).len (fun _ : Fin m' => (1:ℕ)) (σ.symm (σ t))
    rw [Equiv.symm_apply_apply]
    cases t using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      rfl
    | right j =>
      rw [Fin.append_right]
      exact (frozen_start V σ o w Q hx j).2

/-- The pulled piece is a slice of the box of the kept indices. -/
lemma pullPiece_slice {b₁ L : ℝ} {x : Fin I.n → ℕ} (hx : x ∈ Q.starts)
    (ho : DI.Slice b₁ (Groups.head (restrict V σ)).box o)
    (hc : exp b₁ * (M:ℝ)^4 ≤ exp L) :
    DI.Slice L (Groups.head (restrict V σ)).box (pullPiece V σ o w Q x) := by
  refine ⟨fun y hy => ?_,?_,fun j => ?_⟩
  · have h1 : slicePoint V σ y w ∈ (Q.piece x).support := by
      rw [piece_lift V σ o w Q hx,liftPart_support]
      exact Finset.mem_image_of_mem _ hy
    have h2 := Q.inside hx h1
    rw [liftPart_support] at h2
    obtain ⟨y',hy',e⟩ := mem_image.mp h2
    have e' : y' = y := slicePoint_inj V σ w e
    rw [← e']
    exact ho.subset hy'
  · show ((o.step * q : ℕ) : ℝ) ≤ exp L
    push_cast
    have hM : (1:ℝ) ≤ M := by
      have h100 := Q.large
      exact_mod_cast (show 1 ≤ M by omega)
    have hq : (q:ℝ) ≤ (M:ℝ)^4 :=
      (Nat.cast_le.mpr Q.upper).trans (le_self_pow₀ hM (by decide))
    exact (mul_le_mul ho.step hq (Nat.cast_nonneg _) (exp_pos _).le).trans hc
  · have h1 := ho.length j
    have h2 : o.len j ≤ M^4 * (Q.group (σ (Fin.castAdd m' j))).len :=
      le_of_eq_of_le (lift_len_kept V σ o w j).symm (Q.group (σ (Fin.castAdd m' j))).length
    have h2' : (o.len j : ℝ) ≤ (M:ℝ)^4 * (Q.group (σ (Fin.castAdd m' j))).len := by
      exact_mod_cast h2
    show ((Groups.head (restrict V σ)).box.H j : ℝ) * exp (-L) ≤
      ((Q.group (σ (Fin.castAdd m' j))).len : ℝ)
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h1 ⊢
    calc ((Groups.head (restrict V σ)).box.H j : ℝ)
        ≤ (o.len j : ℝ) * exp b₁ := h1
      _ ≤ (M:ℝ)^4 * (Q.group (σ (Fin.castAdd m' j))).len * exp b₁ :=
          mul_le_mul_of_nonneg_right h2' (exp_pos _).le
      _ = (Q.group (σ (Fin.castAdd m' j))).len * (exp b₁ * (M:ℝ)^4) := by ring
      _ ≤ (Q.group (σ (Fin.castAdd m' j))).len * exp L :=
          mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

/-- DS (7) in Astra's form: a large mean, on a piece of a lifted part, of a
phase in the points times a phase that on the slice is a constant times a
phase `ρ` in the kept indices, is a strong phase on the box of the kept
indices. -/
theorem piece_strong {b₁ L : ℝ} {x : Fin I.n → ℕ} (hx : x ∈ Q.starts)
    (ho : DI.Slice b₁ (Groups.head (restrict V σ)).box o)
    (hc : exp b₁ * (M:ℝ)^4 ≤ exp L)
    (F : Pt I.n → ℝ) (χ : Pt I.n → ℂ) (ρ : Pt m → ℝ) (κ : ℂ) (hκ : ‖κ‖ = 1)
    (hχ : ∀ v ∈ (Groups.head (restrict V σ)).box.sites,
      χ (slicePoint V σ v w) = κ * wave (ρ v))
    (hδ : exp (-L) ≤ ‖cavg (Q.piece x).support (fun z => wave (F z) * χ z)‖) :
    Phase.Strong (Groups.head (restrict V σ)).box L
      (fun v => F (slicePoint V σ v w) + ρ v) := by
  have hs := pullPiece_slice V σ o w Q hx ho hc
  refine ⟨pullPiece V σ o w Q x,hs,hδ.trans (le_of_eq ?_)⟩
  rw [piece_lift V σ o w Q hx,cavg_liftPart]
  have e : cavg (pullPiece V σ o w Q x).support
      (fun y => wave (F (slicePoint V σ y w)) * χ (slicePoint V σ y w)) =
      cavg (pullPiece V σ o w Q x).support
        (fun y => κ * wave (F (slicePoint V σ y w) + ρ y)) := by
    apply cavg.congr
    intro y hy
    rw [hχ y (hs.subset hy),wave.add]
    ring
  have e2 : cavg (pullPiece V σ o w Q x).support
      (fun y => κ * wave (F (slicePoint V σ y w) + ρ y)) =
      κ * cavg (pullPiece V σ o w Q x).support
        (fun y => wave (F (slicePoint V σ y w) + ρ y)) := by
    unfold cavg
    rw [← Finset.mul_sum,mul_div_assoc]
  show ‖cavg (pullPiece V σ o w Q x).support
      (fun y => wave (F (slicePoint V σ y w)) * χ (slicePoint V σ y w))‖ =
    ‖cavg (pullPiece V σ o w Q x).support
      (fun y => wave (F (slicePoint V σ y w) + ρ y))‖
  rw [e,e2,norm_mul,hκ,one_mul]

end pull

end DX
end FourTerm

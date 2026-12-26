module

public import FourTermBound.DVXPieces
public import FourTermBound.DVDBFit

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
open DG DG.Pairing DC DB
variable {J : Box} {b E : ℝ} {nb nb' : ℕ} [NeZero nb] [NeZero nb']

/-- A sum over triples of a function of the first and third entries times
a function of the second and third entries. -/
lemma triple_sum {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (z : ℝ)
    (f : α → γ → ℝ) (g : β → γ → ℝ) :
    ∑ p : α × β × γ, z * (f p.1 p.2.2 * g p.2.1 p.2.2) =
      z * ∑ s, (∑ j, g j s) * (∑ i, f i s) := by
  have h1 : ∀ s, (∑ j, g j s) * (∑ i, f i s) = ∑ i, ∑ j, f i s * g j s := by
    intro s
    rw [sum_mul_sum,sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  simp only [Fintype.sum_prod_type]
  refine (sum_congr rfl fun i _ => sum_comm).trans (sum_comm.trans ?_)
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [h1 s,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]

/-- The slightly larger box is not empty. -/
lemma shell_pos {d : ℕ} (m : Fin d → ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (0:ℝ) < (Progression.box m (1+s)).card := by
  have h1 : 0 < (Progression.box m 1).card := by
    rw [box_card_one]
    exact Finset.prod_pos fun j _ => Nat.succ_pos _
  have h2 := card_le_card (Progression.box_mono
    (show (1:ℝ) ≤ 1+s by linarith only [hs]) :
      Progression.box m 1 ⊆ Progression.box m (1+s))
  exact Nat.cast_pos.mpr (lt_of_lt_of_le h1 h2)

lemma pos_parts {z f r : ℝ} (hf : 0 ≤ f) (hr : 0 ≤ r) (h : 0 < z * (f * r)) :
    0 < f ∧ 0 < r := by
  have hfr : f * r ≠ 0 := by
    intro e
    rw [e,mul_zero] at h
    exact lt_irrefl 0 h
  exact ⟨lt_of_le_of_ne hf (fun e => hfr (by rw [← e,zero_mul])),
    lt_of_le_of_ne hr (fun e => hfr (by rw [← e,mul_zero]))⟩

namespace Pieces
variable {A : Cell J b}

omit [NeZero nb] in
/-- The left pieces are nonnegative. -/
lemma f_nonneg (T : Pieces A nb E) (i : ZMod nb) (x : Pt J.n) : 0 ≤ T.f i x := by
  by_cases h : ∃ v ∈ Progression.box A.m (1+Mesh.slack b),
      pad J x = Progression.point J A.V A.c v
  · obtain ⟨v,hv,he⟩ := h
    rw [T.val i x v hv he]
    exact mul_nonneg (T.wcap x).1 (tent_cap i _).1
  · rw [T.zero i x fun v hv he => h ⟨v,hv,he⟩]

/-- The family of one type: the left pieces read at every translation `s`
of the padded group, the right pieces of the cell for the anchor `h₀`, all
of weight one over the number of points of the slightly larger box. -/
def typeFamily (T : Pieces A nb E) (n' : ℕ) (h₀ : Residue J) :
    Family (Residue J) (ZMod nb × ZMod n' × Padded J) where
  left p y := T.f p.1 (read J y + sect J p.2.2)
  right p y := rpiece A n' p.2.1 (h₀ - lower J p.2.2) y
  weight _ := 1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ)
  nn _ := one_div_nonneg.mpr (Nat.cast_nonneg _)

/-- The lower weights of one type: the part of the family, kept only at
the translations that put the point on the cell itself. -/
def typeq (T : Pieces A nb E) (n' : ℕ) (h₀ h : Residue J) :
    ZMod nb × ZMod n' × Padded J → Residue J → ℝ :=
  fun p y => 1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) *
    (T.f p.1 (read J y + sect J p.2.2) *
      (if On A p.2.2 y then rpiece A n' p.2.1 (h₀ - lower J p.2.2) (y + h) else 0))

omit [NeZero nb] [NeZero nb'] in
lemma typeq_pos (T : Pieces A nb E) {h₀ h : Residue J}
    {p : ZMod nb × ZMod nb' × Padded J} {y : Residue J}
    (hq : 0 < T.typeq nb' h₀ h p y) :
    On A p.2.2 y ∧ 0 < T.f p.1 (read J y + sect J p.2.2) ∧
      0 < rpiece A nb' p.2.1 (h₀ - lower J p.2.2) (y + h) := by
  change 0 < 1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) *
    (T.f p.1 (read J y + sect J p.2.2) *
      (if On A p.2.2 y then rpiece A nb' p.2.1 (h₀ - lower J p.2.2) (y + h) else 0)) at hq
  by_cases c : On A p.2.2 y
  · rw [ite_eq_left c] at hq
    have h2 := pos_parts (T.f_nonneg _ _) (rpiece_cap A _ _ _).1 hq
    exact ⟨c,h2.1,h2.2⟩
  · rw [ite_eq_right c,mul_zero,mul_zero] at hq
    exact absurd hq (lt_irrefl 0)

omit [NeZero nb] [NeZero nb'] in
/-- The right pieces have values in `[0,1]`. -/
lemma type_right (T : Pieces A nb E) (h₀ : Residue J)
    (p : ZMod nb × ZMod nb' × Padded J) :
    Capped ((T.typeFamily nb' h₀).right p) 1 :=
  ⟨fun y => (rpiece_cap A p.2.1 (h₀ - lower J p.2.2) y).1,
    fun y => (rpiece_cap A p.2.1 (h₀ - lower J p.2.2) y).2⟩

/-- One type is a fit for every shift that differs from the anchor by a
step of twice the box of the cell, with loss at most the dimension times
the slack. -/
theorem type_fit (T : Pieces A nb E) (h₀ h : Residue J) (l : Pt A.d)
    (hl : l ∈ Progression.box A.m 2) (hstep : step J A.V l = h - h₀) {ρ : ℝ}
    (hρ : (A.d:ℝ) * Mesh.slack b ≤ ρ) :
    (T.typeFamily nb' h₀).Fit h ρ
      (fun _ => 1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ))
      (T.typeq nb' h₀ h) where
  bounds p := ⟨one_div_nonneg.mpr (Nat.cast_nonneg _),le_rfl⟩
  upper y := by
    have hc := shell_pos A.m (Mesh.slack_pos b).le
    have e := triple_sum (1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ))
      (fun (i : ZMod nb) (s : Padded J) => T.f i (read J y + sect J s))
      (fun (i' : ZMod nb') (s : Padded J) => rpiece A nb' i' (h₀ - lower J s) (y + h))
    have hu := T.upper (nb' := nb') h₀ (y + h) y
    refine e.trans_le ?_
    show 1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) *
      (∑ s : Padded J, (∑ i' : ZMod nb', rpiece A nb' i' (h₀ - lower J s) (y + h)) *
        (∑ i, T.f i (read J y + sect J s))) ≤ 1
    exact (mul_le_mul_of_nonneg_left hu (one_div_nonneg.mpr hc.le)).trans_eq
      (one_div_mul_cancel hc.ne')
  low y := by
    have hc := shell_pos A.m (Mesh.slack_pos b).le
    have e := triple_sum (1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ))
      (fun (i : ZMod nb) (s : Padded J) => T.f i (read J y + sect J s))
      (fun (i' : ZMod nb') (s : Padded J) =>
        if On A s y then rpiece A nb' i' (h₀ - lower J s) (y + h) else 0)
    have hs : ∀ s : Padded J,
        (∑ i' : ZMod nb',
          if On A s y then rpiece A nb' i' (h₀ - lower J s) (y + h) else 0) =
        if On A s y then ∑ i' : ZMod nb', rpiece A nb' i' (h₀ - lower J s) (y + h)
          else 0 := by
      intro s
      by_cases c : On A s y
      · rw [ite_eq_left c]
        exact sum_congr rfl fun i' _ => ite_eq_left c
      · rw [ite_eq_right c]
        exact sum_eq_zero fun i' _ => ite_eq_right c
    have hlow := T.low (nb' := nb') h₀ h y l hl hstep
    have e2 : (∑ s : Padded J, (∑ i' : ZMod nb',
          if On A s y then rpiece A nb' i' (h₀ - lower J s) (y + h) else 0) *
        (∑ i, T.f i (read J y + sect J s))) = (Progression.box A.m 1).card :=
      (sum_congr rfl fun s _ => by rw [hs s]).trans hlow
    have e3 : ∑ p, T.typeq nb' h₀ h p y =
        1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) *
          ((Progression.box A.m 1).card : ℝ) := by
      refine e.trans ?_
      show 1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) *
        (∑ s : Padded J, (∑ i' : ZMod nb',
          if On A s y then rpiece A nb' i' (h₀ - lower J s) (y + h) else 0) *
        (∑ i, T.f i (read J y + sect J s))) = _
      rw [e2]
    have hloss := shell_loss A.m (Mesh.slack_pos b).le
    refine le_of_le_of_eq ?_ e3.symm
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ hc]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hρ]) hc.le).trans hloss
  valid p y := by
    have hz : (0:ℝ) ≤ 1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) :=
      one_div_nonneg.mpr (Nat.cast_nonneg _)
    have hf := T.f_nonneg p.1 (read J y + sect J p.2.2)
    have hr := (rpiece_cap A p.2.1 (h₀ - lower J p.2.2) (y + h)).1
    have hite : 0 ≤ (if On A p.2.2 y then
          rpiece A nb' p.2.1 (h₀ - lower J p.2.2) (y + h) else 0) ∧
        (if On A p.2.2 y then rpiece A nb' p.2.1 (h₀ - lower J p.2.2) (y + h) else 0) ≤
          rpiece A nb' p.2.1 (h₀ - lower J p.2.2) (y + h) := by
      by_cases c : On A p.2.2 y
      · rw [ite_eq_left c]
        exact ⟨hr,le_rfl⟩
      · rw [ite_eq_right c]
        exact ⟨le_rfl,hr⟩
    show 0 ≤ 1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) *
        (T.f p.1 (read J y + sect J p.2.2) *
          (if On A p.2.2 y then rpiece A nb' p.2.1 (h₀ - lower J p.2.2) (y + h) else 0)) ∧
      1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) *
        (T.f p.1 (read J y + sect J p.2.2) *
          (if On A p.2.2 y then rpiece A nb' p.2.1 (h₀ - lower J p.2.2) (y + h) else 0)) ≤
      1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) *
        (T.f p.1 (read J y + sect J p.2.2) *
          rpiece A nb' p.2.1 (h₀ - lower J p.2.2) (y + h))
    exact ⟨mul_nonneg hz (mul_nonneg hf hite.1),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hite.2 hf) hz⟩

/-- Near-constancy for one type: under the template identity for the
character `ξ` on the box of the cell, two points with a positive lower
weight on the same piece have close values of the character. -/
theorem type_near (T : Pieces A nb E) (h₀ h : Residue J) (l : Pt A.d)
    (hl : l ∈ Progression.box A.m 2) (hstep : step J A.V l = h - h₀)
    (ξ : Residue J) (κ₀ : ℂ) (hκ : ‖κ₀‖ = 1) {ε : ℝ}
    (htemp : ∀ v ∈ Progression.box A.m 1, ‖(dual J).χ ξ (step J A.V v) -
      κ₀ * wave (T.R.eval v) * wave ((negQuad A.Q).eval (v + l))‖ ≤ ε)
    (p : ZMod nb × ZMod nb' × Padded J) (x y : Residue J)
    (hx : 0 < T.typeq nb' h₀ h p x) (hy : 0 < T.typeq nb' h₀ h p y) :
    ‖(dual J).χ ξ x - (dual J).χ ξ y‖ ≤ 2*ε + 16/(nb:ℝ) + 16/(nb':ℝ) := by
  obtain ⟨cx,fx,rx⟩ := T.typeq_pos hx
  obtain ⟨cy,fy,ry⟩ := T.typeq_pos hy
  exact T.near h₀ h l hl hstep ξ κ₀ hκ htemp p.1 p.2.1 p.2.2 cx cy fx fy rx ry

/-- The cost of one type. -/
theorem type_cost (T : Pieces A nb E) (h₀ : Residue J) :
    (T.typeFamily nb' h₀).cost ≤ (nb:ℝ) * (nb':ℝ) * exp (cellGap b) := by
  have hc := shell_pos A.m (Mesh.slack_pos b).le
  have hsub := card_le_card (Progression.box_mono
    (show (1:ℝ) ≤ 1 + Mesh.slack b by linarith only [(Mesh.slack_pos b).le]) :
      Progression.box A.m 1 ⊆ Progression.box A.m (1+Mesh.slack b))
  have hd := A.dense
  have e : (T.typeFamily nb' h₀).cost = (nb:ℝ) * (nb':ℝ) *
      (Fintype.card (Padded J):ℝ) *
      (1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ)) := by
    unfold Family.cost
    show ∑ _p : ZMod nb × ZMod nb' × Padded J,
      1 / ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) = _
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card,
      nsmul_eq_mul]
    push_cast
    ring
  have h1 : (Fintype.card (Padded J):ℝ) ≤
      exp (cellGap b) * ((Progression.box A.m (1+Mesh.slack b)).card : ℝ) := by
    have h2 : (Fintype.card (Padded J):ℝ) =
        exp (cellGap b) * (exp (-(cellGap b)) * Fintype.card (Padded J)) := by
      rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hd.trans (Nat.cast_le.mpr hsub)) (exp_pos _).le
  rw [e]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (one_div_nonneg.mpr hc.le)).trans_eq ?_
  rw [mul_assoc,mul_assoc (exp (cellGap b)),mul_one_div_cancel hc.ne',mul_one]

end Pieces

end DX
end FourTerm

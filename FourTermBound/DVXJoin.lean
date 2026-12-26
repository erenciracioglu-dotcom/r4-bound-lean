module

public import FourTermBound.DVDBFit

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DB
variable {G Θ ι : Type} [Fintype G] [AddCommGroup G] [Fintype Θ] [Fintype ι]

/-- The family made of one trivial piece (left and right equal to one,
weight one) and of all the pieces of the families `F θ`. -/
def joinFamily (F : Θ → Family G ι) : Family G (Option (Θ × ι)) where
  left o x := o.elim 1 (fun p => (F p.1).left p.2 x)
  right o x := o.elim 1 (fun p => (F p.1).right p.2 x)
  weight o := o.elim 1 (fun p => (F p.1).weight p.2)
  nn o := by
    cases o with
    | none => exact zero_le_one
    | some p => exact (F p.1).nn p.2

/-- Weights of the joined family that live on the pieces of one `θ`. -/
def pick (θ : Θ) (z : ι → ℝ) : Option (Θ × ι) → ℝ :=
  fun o => o.elim 0 (fun p => if p.1 = θ then z p.2 else 0)

def pickq (θ : Θ) (q : ι → G → ℝ) : Option (Θ × ι) → G → ℝ :=
  fun o x => o.elim 0 (fun p => if p.1 = θ then q p.2 x else 0)

omit [Fintype G] [AddCommGroup G] in
lemma sum_pick (θ : Θ) (g : Option (Θ × ι) → ℝ) (g0 : ι → ℝ) (h0 : g none = 0)
    (hs : ∀ θ' p, g (some (θ',p)) = if θ' = θ then g0 p else 0) :
    ∑ o, g o = ∑ p, g0 p := by
  rw [Fintype.sum_option,h0,zero_add,Fintype.sum_prod_type]
  simp only [hs]
  rw [Finset.sum_eq_single θ]
  · simp
  · intro θ' _ hne
    simp [hne]
  · intro h
    exact absurd (mem_univ θ) h

omit [Fintype G] in
/-- A fit of one of the families is a fit of the joined family. -/
theorem join_fit (F : Θ → Family G ι) (θ : Θ) {h : G} {ρ : ℝ} {z : ι → ℝ}
    {q : ι → G → ℝ} (hf : (F θ).Fit h ρ z q) :
    (joinFamily F).Fit h ρ (pick θ z) (pickq θ q) where
  bounds o := by
    cases o with
    | none => exact ⟨le_rfl,zero_le_one⟩
    | some p =>
      obtain ⟨θ',i⟩ := p
      show 0 ≤ (if θ' = θ then z i else 0) ∧ (if θ' = θ then z i else 0) ≤ (F θ').weight i
      by_cases e : θ' = θ
      · subst e
        rw [ite_eq_left rfl]
        exact hf.bounds i
      · rw [ite_eq_right e]
        exact ⟨le_rfl,(F θ').nn i⟩
  upper x := by
    rw [sum_pick θ (fun o => (joinFamily F).part h (pick θ z) o x)
      (fun p => (F θ).part h z p x)
      (by
        show (0:ℝ) * ((1:ℝ) * 1) = 0
        rw [zero_mul])
      (fun θ' p => by
        show (if θ' = θ then z p else 0) * ((F θ').left p x * (F θ').right p (x+h)) =
          if θ' = θ then (F θ).part h z p x else 0
        by_cases e : θ' = θ
        · subst e
          rw [ite_eq_left rfl,ite_eq_left rfl]
          rfl
        · rw [ite_eq_right e,ite_eq_right e,zero_mul])]
    exact hf.upper x
  low x := by
    rw [sum_pick θ (fun o => pickq θ q o x) (fun p => q p x) rfl (fun θ' p => rfl)]
    exact hf.low x
  valid o x := by
    cases o with
    | none =>
      show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0 * ((1:ℝ) * 1)
      rw [zero_mul]
      exact ⟨le_rfl,le_rfl⟩
    | some p =>
      obtain ⟨θ',i⟩ := p
      show 0 ≤ (if θ' = θ then q i x else 0) ∧ (if θ' = θ then q i x else 0) ≤
        (if θ' = θ then z i else 0) * ((F θ').left i x * (F θ').right i (x+h))
      by_cases e : θ' = θ
      · subst e
        rw [ite_eq_left rfl,ite_eq_left rfl]
        exact hf.valid i x
      · rw [ite_eq_right e,ite_eq_right e,zero_mul]
        exact ⟨le_rfl,le_rfl⟩

omit [Fintype G] [AddCommGroup G] [Fintype Θ] [Fintype ι] in
lemma pickq_pos {θ : Θ} {q : ι → G → ℝ} {o : Option (Θ × ι)} {x : G}
    (h : 0 < pickq θ q o x) : ∃ p, o = some (θ,p) ∧ 0 < q p x := by
  cases o with
  | none => exact absurd h (lt_irrefl 0)
  | some p' =>
    obtain ⟨θ',p⟩ := p'
    change 0 < (if θ' = θ then q p x else 0) at h
    by_cases e : θ' = θ
    · subst e
      rw [ite_eq_left rfl] at h
      exact ⟨p,rfl,h⟩
    · rw [ite_eq_right e] at h
      exact absurd h (lt_irrefl 0)

omit [Fintype G] [AddCommGroup G] [Fintype Θ] [Fintype ι] in
/-- A property of pairs of points on a common piece passes to the joined
family. -/
theorem join_near {θ : Θ} {q : ι → G → ℝ} {P : G → G → Prop}
    (hq : ∀ p x y, 0 < q p x → 0 < q p y → P x y) :
    ∀ o x y, 0 < pickq θ q o x → 0 < pickq θ q o y → P x y := by
  intro o x y hx hy
  obtain ⟨p,ep,hp⟩ := pickq_pos hx
  obtain ⟨p',ep',hp'⟩ := pickq_pos hy
  have e : p = p' := by
    have h1 := Option.some.inj (ep.symm.trans ep')
    exact (Prod.mk.inj h1).2
  rw [← e] at hp'
  exact hq p x y hp hp'

/-- The weights that use the trivial piece alone. -/
def unit0 : Option (Θ × ι) → ℝ := fun o => o.elim 1 (fun _ => 0)

omit [Fintype G] in
/-- The trivial piece alone is a fit for every shift: it covers
everything. -/
theorem join_unit (F : Θ → Family G ι) (h : G) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (joinFamily F).Fit h ρ (unit0 (Θ := Θ) (ι := ι)) (fun o _ => unit0 o) where
  bounds o := by
    cases o with
    | none => exact ⟨zero_le_one,le_rfl⟩
    | some p => exact ⟨le_rfl,(F p.1).nn p.2⟩
  upper x := by
    rw [Fintype.sum_option]
    have h0 : ∑ p : Θ × ι, (joinFamily F).part h (unit0 (Θ := Θ) (ι := ι)) (some p) x = 0 :=
      sum_eq_zero fun p _ => by
        show (0:ℝ) * ((F p.1).left p.2 x * (F p.1).right p.2 (x+h)) = 0
        rw [zero_mul]
    rw [h0,add_zero]
    show (1:ℝ) * ((1:ℝ) * 1) ≤ 1
    rw [mul_one,mul_one]
  low x := by
    rw [Fintype.sum_option]
    have h0 : ∑ p : Θ × ι, unit0 (some p) = (0:ℝ) := sum_eq_zero fun p _ => rfl
    rw [h0,add_zero]
    show 1 - ρ ≤ (1:ℝ)
    linarith only [hρ]
  valid o x := by
    cases o with
    | none =>
      show (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 * ((1:ℝ) * 1)
      rw [mul_one,mul_one]
      exact ⟨zero_le_one,le_rfl⟩
    | some p =>
      show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0 * ((F p.1).left p.2 x * (F p.1).right p.2 (x+h))
      rw [zero_mul]
      exact ⟨le_rfl,le_rfl⟩

omit [Fintype G] [AddCommGroup G] in
/-- The cost of the joined family. -/
lemma join_cost (F : Θ → Family G ι) :
    (joinFamily F).cost = 1 + ∑ θ, (F θ).cost := by
  unfold Family.cost
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  rfl

end DX
end FourTerm

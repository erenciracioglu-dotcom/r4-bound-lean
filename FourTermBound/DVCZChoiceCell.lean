module

public import FourTermBound.DVCZRemove

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

/-- The upper bound at one stage is obtained using the next stage's
bounds on smaller cells. Fees are per added character. -/
structure Step (G : Type) [AddCommGroup G] where
  parent : Finset G
  f : G → ℝ
  old : ℝ
  next : ℝ
  amount : ℝ
  limit : ℝ
  fee : ℝ
  save : ℝ
  present : parent.Nonempty
  nn : ∀ z, 0 ≤ f z
  positive : 0 ≤ next
  drop : next ≤ old
  budget : 0 ≤ amount
  base : 0 ≤ limit
  pays : 0 ≤ fee
  cheap : 4*fee ≤ limit
  saves : 0 < save
  small : save ≤ 1/10000

namespace Step
variable {J : Step G}
def target (J : Step G) := (1-J.save)*J.amount
def ratio (J : Step G) (A : Finset G) := density A (size J.parent)
def Goal (J : Step G) (A C : Finset G) :=
  ∀ z, node A C (size J.parent) (test J.f J.old z) ≤ J.target * weight A C (size J.parent)

structure Choice (J : Step G) (V : Finset G) (d : ℝ) : Prop where
  ok : 0 ≤ d
  live : V.Nonempty
  pad : ∃ P, Covers P J.parent V ∧ size J.parent ≤ size P ∧ size P/size J.parent ≤ 2
  child : Child V J.f J.next (J.amount*exp (J.fee*d))

def Calm (J : Step G) (A : Finset G) :=
  ∀ V d, J.Choice V d → ∀ x, localD V A x ≤ 1000*exp (J.limit*d)*J.ratio A

omit [Fintype G] in
lemma half (J : Step G) : 1/2 ≤ 1-J.save := by linarith only [J.small]

omit [Fintype G] in
lemma parent_pos (J : Step G) : 0 < size J.parent := size_pos.mpr J.present

omit [Fintype G] in
lemma ratio_pos (J : Step G) (ha : A.Nonempty) : 0 < J.ratio A := density_pos ha J.parent_pos

omit [Fintype G] in
lemma goal_swap (h : J.Goal A C) : J.Goal C A := by
  intro z
  rw [node_swap,weight_swap]
  exact h z

omit [Fintype G] in
lemma goal_empty (J : Step G) (C : Finset G) : J.Goal ∅ C := by
  intro z
  simp [node,total,weight,pot,density,size]

omit [Fintype G] in
lemma reduce (h : ¬ J.Calm A) (ha : A.Nonempty) (hc : C ⊆ J.parent)
    (hC : C.Nonempty)
    (ih : ∀ A' ⊆ A, A'.card < A.card → J.Goal A' C) : J.Goal A C := by
  unfold Calm at h
  push Not at h
  obtain ⟨V,d,hh,x,hx⟩ := h
  obtain ⟨P,hp,hp',hp''⟩ := hh.pad
  have hr := J.ratio_pos ha
  have hl := rest_lt (lt_trans (by positivity) hx)
  have hm := ((lt_div_iff₀ hr).mpr hx).le
  intro z
  exact remove (hp.sub hc) hh.live hp' hp'' ha hC J.parent_pos J.budget J.half
    J.cheap hh.ok J.base (hh.child.mono J.drop le_rfl) hm
    (ih _ (rest_sub _ _ _) hl z)
end Step

end CZ
end FourTerm

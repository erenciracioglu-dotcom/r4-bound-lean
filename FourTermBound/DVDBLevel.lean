module

public import FourTermBound.DVDBSigned

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : CZ.Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}
structure Level (G : Type) [AddCommGroup G] where
  parent : Finset G
  f : G → ℝ
  g : G → ℝ
  old : ℝ
  next : ℝ
  amount : ℝ
  limit : ℝ
  fee : ℝ
  save : ℝ
  present : parent.Nonempty
  base_nn : ∀ z, 0 ≤ g z
  nn : ∀ z, 0 ≤ f z
  positive : 0 ≤ next
  drop : next ≤ old
  budget : 0 ≤ amount
  base : 0 ≤ limit
  pays : 0 ≤ fee
  cheap : 4*fee ≤ limit
  saves : 0 < save
  small : save ≤ 1/10000

namespace Level
variable {J : Level G}
def target (J : Level G) := (1-J.save)*J.amount
def ratio (J : Level G) (A : Finset G) := density A (size J.parent)
def Goal (J : Level G) (A C : Finset G) :=
  ∀ z, node A C (size J.parent) (test (signed J.f J.g J.old) 0 z) ≤ J.target * weight A C (size J.parent)

structure Choice (J : Level G) (V : Finset G) (d : ℝ) : Prop where
  ok : 0 ≤ d
  live : V.Nonempty
  pad : ∃ P, Covers P J.parent V ∧ size J.parent ≤ size P ∧ size P/size J.parent ≤ 2
  child : Child V (signed J.f J.g J.next) 0 (J.amount*exp (J.fee*d))

def Calm (J : Level G) (A : Finset G) :=
  ∀ V d, J.Choice V d → ∀ x, localD V A x ≤ 1000*exp (J.limit*d)*J.ratio A

omit [Fintype G] in
lemma half (J : Level G) : 1/2 ≤ 1-J.save := by linarith only [J.small]

omit [Fintype G] in
lemma parent_pos (J : Level G) : 0 < size J.parent := size_pos.mpr J.present

omit [Fintype G] in
lemma ratio_pos (J : Level G) (ha : A.Nonempty) : 0 < J.ratio A := density_pos ha J.parent_pos

omit [Fintype G] in
lemma goal_swap (h : J.Goal A C) : J.Goal C A := by
  intro z
  rw [node_swap,weight_swap]
  exact h z

omit [Fintype G] in
lemma goal_empty (J : Level G) (C : Finset G) : J.Goal ∅ C := by
  intro z
  simp [node,CZ.total,weight,pot,density,size]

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
    J.cheap hh.ok J.base (weaker hh.child J.drop J.base_nn) hm
    (ih _ (rest_sub _ _ _) hl z)
end Level
namespace Level
variable {J : Level G}

omit [Fintype G] in
lemma inherit_calm (J : Level G)
    (solve : ∀ A ⊆ J.parent, ∀ C ⊆ J.parent, A.Nonempty → C.Nonempty →
      J.Calm A → J.Calm C → J.Goal A C) : Child J.parent (signed J.f J.g J.old) 0 J.target := by
  intro A ha C hc
  change J.Goal A C
  generalize he : A.card+C.card = n
  induction n using Nat.strong_induction_on generalizing A C with
  | ind n ih =>
    rcases A.eq_empty_or_nonempty with hA|hA
    · subst A; exact J.goal_empty C
    rcases C.eq_empty_or_nonempty with hC|hC
    · subst C; exact goal_swap (J.goal_empty A)
    by_cases h₁ : J.Calm A
    · by_cases h₂ : J.Calm C
      · exact solve A ha C hc hA hC h₁ h₂
      apply goal_swap
      exact reduce h₂ hC ha hA (fun C' hs ht =>
        ih (C'.card+A.card) (by omega) C' (hs.trans hc) A ha rfl)
    exact reduce h₁ hA hc hC (fun A' hs ht =>
      ih (A'.card+C.card) (by omega) A' (hs.trans ha) C hc rfl)

omit [Fintype G] in
lemma stop (J : Level G) (hf : ∀ x, J.f x ≤ exp u) (ht : exp (-9*u) ≤ J.target)
    (ha : A ⊆ J.parent) (hc : C ⊆ J.parent)
    (hs : J.ratio A ≤ exp (-20*u)) : J.Goal A C := by
  intro z
  have hw : J.ratio A ≤ exp (-10*u)^2 := by
    rw [← exp_nat_mul]
    exact hs.trans_eq (by push_cast; ring_nf)
  have hh (x) : test (signed J.f J.g J.old) 0 z x ≤ exp u :=
    by
      rw [test,sub_zero,signed]
      exact (sub_le_self _ (mul_nonneg (J.positive.trans J.drop) (J.base_nn _))).trans (hf _)
  apply (node_small ha hc J.present hh (exp_pos _).le (exp_pos _).le hw).trans
  apply mul_le_mul_of_nonneg_right _ (weight_nn _ _ _)
  rw [← exp_add,show u+-10*u = -9*u by ring]
  exact ht
end Level
namespace Level
variable {J : Level G}

structure Active (J : Level G) (L Q : Finset G) (μ : CZ.Law G) (q : ℝ)
    (V : Finset G) (d : ℝ) : Prop where
  choice : J.Choice V d
  cover : Covers Q L V
  stable : Stable μ V q

structure Match (J : Level G) where
  pad : Finset G
  inner : Finset G
  larger : Finset G
  law : CZ.Law G
  q : ℝ
  m : ℕ
  picked : J.Choice inner 0
  cover : Covers pad J.parent inner
  large : size J.parent ≤ size pad
  outerCost : size pad / size J.parent ≤ 1+J.save
  bigger : size inner ≤ size larger
  innerCost : size larger / size inner ≤ 1+J.save
  overlap : 1-3*J.save ≤ CZ.overlap law inner
  nonneg : 0 ≤ q
  shiftCost : q ≤ 1+J.save
  shift : q^2 * J.next ≤ J.old
  copies : 0 < m
  variance : (1+1/(400*m))*size larger ≤ (1+1/(200*m))*size inner
  enough : 100*J.save ≤ 1/(10^18:ℝ)*(1/(400*m))/4
  light : 10^9 * J.fee ≤ J.save * J.limit
  standard : ∃ V, J.Active inner larger law q V 0

namespace Match
variable {T : Match J}

def Improved (T : Match J) (A : Finset G) :=
  ∃ V d r, J.Active T.inner T.larger T.law T.q V d ∧
    Lifted A V (size T.inner) r T.m ∧ 2*(J.limit*d) ≤ r/(100*T.m)

def Decides (T : Match J) (u : ℝ) :=
  ∀ A ⊆ T.inner, ∀ C ⊆ T.inner,
    exp (-30*u) ≤ density A (size T.inner) → exp (-30*u) ≤ density C (size T.inner) →
    ∀ z, joint T.law A C (size T.inner) (test (signed J.f J.g J.old) 0 z) ≤ 0 ∨
      T.Improved A ∨ T.Improved C

lemma live (T : Match J) : 0 < size T.inner := size_pos.mpr T.picked.live

lemma pad_live (T : Match J) : T.pad.Nonempty := size_pos.mp (J.parent_pos.trans_le T.large)

lemma bigger_live (T : Match J) : T.larger.Nonempty := size_pos.mp (T.live.trans_le T.bigger)

lemma upper (T : Match J) (ha : J.Calm A) (x : G) :
    localD T.inner A x ≤ 1000*J.ratio A := by
  simpa only [mul_zero,exp_zero,mul_one] using ha T.inner 0 T.picked x

lemma cap (T : Match J) (ha : J.Calm A) (x : G)
    (hd : J.ratio A ≤ 10^5 * localD T.inner A x) (hv : J.Choice V d) (y : G) :
    localD V (piece T.inner A x) y ≤ 10^8*exp (J.limit*d)*localD T.inner A x := by
  have he : piece V (piece T.inner A x) y ⊆ piece V A (x+y) := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨h₁,by rw [add_assoc]; exact (mem_filter.mp h₂).2⟩
  apply le_trans (div_le_div_of_nonneg_right (size_mono he) (size_nonneg V))
  apply (ha V d hv (x+y)).trans
  exact (mul_le_mul_of_nonneg_left hd (show 0 ≤ 1000*exp (J.limit*d) by positivity)).trans_eq
    (by ring)

end Match
end Level
namespace Level
variable {J : Level G}
namespace Match
variable {T : Match J}

lemma peak_limit (T : Match J) (ha : J.Calm A) (x : G)
    (hd : J.ratio A ≤ 10^5 * localD T.inner A x)
    (hx : 0 < localD T.inner A x) (hv : J.Choice V d)
    (hl : Lifted (piece T.inner A x) V (size T.inner) r T.m)
    (hr : 2*(J.limit*d) ≤ r/(100*T.m)) :
    exp (J.limit*d) ≤ 10^8 := by
  obtain ⟨y,hy⟩ := hl.highest
  have hu := (exp_monotone hr).trans (hy.trans ((div_le_iff₀ hx).mpr (T.cap ha x hd hv y)))
  rw [two_mul,exp_add] at hu
  exact le_of_mul_le_mul_right hu (exp_pos _)

lemma peak_cap (T : Match J) (ha : J.Calm A) (x : G)
    (hd : J.ratio A ≤ 10^5 * localD T.inner A x)
    (hx : 0 < localD T.inner A x) (hv : J.Choice V d)
    (hp : exp (J.limit*d) ≤ 10^8) (y : G) :
    localD V (piece T.inner A x) y / localD T.inner A x ≤ 10^16 := by
  apply (div_le_iff₀ hx).mpr
  apply (T.cap ha x hd hv y).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) hx.le

lemma fee_cost (T : Match J) (hd : 0 ≤ d)
    (hp : exp (J.limit*d) ≤ 10^8) : exp (J.fee*d) ≤ 1+J.save := by
  have he := (add_one_le_exp _).trans hp
  have hs : 2*(J.fee*d) ≤ J.save := by
    linarith only [mul_le_mul_of_nonneg_right T.light hd,
      mul_le_mul_of_nonneg_left he J.saves.le,J.saves]
  exact (exp_slight (mul_nonneg J.pays hd) (by linarith only [hs,J.small])).trans
    (by linarith only [hs])

lemma improved_cost (T : Match J) (ha : J.Calm A)
    (hc : C.Nonempty)
    (hx : 0 < localD T.inner A x) (hd : J.ratio A ≤ 10^5*localD T.inner A x)
    (hs : T.Improved (piece T.inner A x)) :
    ∃ V d, J.Active T.inner T.larger T.law T.q V d ∧
      exp (J.fee*d) ≤ 1+J.save ∧
      ReturnedCost T.larger V (piece T.inner A x) C (size T.inner)
        (1 - 1/(10^18:ℝ)*(1/(400*T.m))/4) := by
  obtain ⟨V,d,r,h,hg,hr⟩ := hs
  have hp := peak_limit T ha x hd hx h.choice hg hr
  refine ⟨V,d,h,T.fee_cost h.choice.ok hp,?_⟩
  have hh : (piece T.inner A x).Nonempty :=
    size_pos.mp (lt_of_not_ge (fun hn =>
      (not_le.mpr hx) (div_nonpos_of_nonpos_of_nonneg hn T.live.le)))
  exact cost_strict (h.cover.sub (piece_sub _ _ _)) h.choice.live hh hc T.live
    T.bigger hg (by norm_num : (1:ℝ) ≤ 10^16) (T.peak_cap ha x hd hx h.choice hp)
    (by norm_num) (by norm_num) T.variance
end Match
end Level
end DB
end FourTerm

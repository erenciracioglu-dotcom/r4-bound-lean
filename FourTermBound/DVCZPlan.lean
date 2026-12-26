module

public import FourTermBound.DVCZCalm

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

namespace Step
variable {J : Step G}

structure Active (J : Step G) (L Q : Finset G) (μ : Law G) (q : ℝ)
    (V : Finset G) (d : ℝ) : Prop where
  choice : J.Choice V d
  cover : Covers Q L V
  stable : Stable μ V q

structure Match (J : Step G) where
  pad : Finset G
  inner : Finset G
  larger : Finset G
  law : Law G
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
    ∀ z, joint T.law A C (size T.inner) (test J.f J.old z) ≤ 0 ∨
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
end Step

end CZ
end FourTerm

module

public import FourTermBound.DVCZSpan
public import FourTermBound.DVCZMatching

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

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

def padded (Γ : Finset (CharG G)) (r H : ℝ) := ball Γ (r+r/H)
def core (Γ : Finset (CharG G)) (r H : ℝ) := ball Γ (r-r/H)

namespace Fine
variable (hr : Fine Γ r H ρ)
include hr

lemma up (hh : 0 < H) : ball Γ r ⊆ padded Γ r H :=
  ball_mono Γ (le_add_of_nonneg_right (div_nonneg hr.pos.le hh.le))

lemma down (hh : 0 < H) : core Γ r H ⊆ ball Γ r :=
  ball_mono Γ (sub_le_self _ (div_nonneg hr.pos.le hh.le))

lemma live : 0 < size (ball Γ r) := size_pos.mpr (ball_ne _ hr.pos.le)
lemma pad_live (hh : 0 < H) : 0 < size (padded Γ r H) :=
  hr.live.trans_le (size_mono (hr.up hh))

lemma ratio (hh : 0 < H) (hs : 0 ≤ ρ) :
    size (padded Γ r H) / size (ball Γ r) ≤ 1+ρ :=
  (div_le_iff₀ hr.live).mpr (hr.reg.trans
    (mul_le_mul_of_nonneg_left (size_mono (hr.down hh)) (by positivity)))

lemma lower (hh : 0 < H) (hs : 0 ≤ ρ) :
    1-ρ ≤ size (ball Γ r)/size (padded Γ r H) := by
  rw [le_div_iff₀ (hr.pad_live hh)]
  have he := (div_le_iff₀ hr.live).mp (hr.ratio hh hs)
  linarith only [he,mul_le_mul_of_nonneg_left (size_mono (hr.up hh)) hs]

lemma lower_core (hh : 0 < H) (hs : 0 ≤ ρ) :
    1-ρ ≤ density (core Γ r H) (size (ball Γ r)) := by
  rw [density,le_div_iff₀ hr.live]
  have he : size (padded Γ r H) ≤ (1+ρ)*size (core Γ r H) := hr.reg
  linarith only [he,size_mono (hr.up hh),mul_le_mul_of_nonneg_left (size_mono (hr.down hh)) hs]

omit hr in
lemma covers (hv : V ⊆ ball Γ (r/H)) : Covers (padded Γ r H) (ball Γ r) V :=
  fun _ hx _ hy => ball_sub hx (hv hy) le_rfl

omit hr in
lemma plus (hu : u+u ≤ r/H) (hx : x ∈ ball Γ u) (hy : y ∈ ball Γ u)
    (hz : z ∈ ball Γ r) : x-y+z ∈ padded Γ r H :=
  ball_add (ball_sub hx hy hu) hz (add_comm _ _).le

omit hr in
lemma minus (hu : u+u ≤ r/H) (hx : x ∈ ball Γ u) (hy : y ∈ ball Γ u)
    (hz : z ∈ ball Γ r) : x-y-z ∈ padded Γ r H :=
  ball_sub (ball_sub hx hy hu) hz (add_comm _ _).le

omit hr in
lemma inside (hu : u+u ≤ r/H) (hx : x ∈ ball Γ u) (hy : y ∈ ball Γ u)
    (hz : z ∈ core Γ r H) : x-y-z ∈ ball Γ r :=
  ball_sub (ball_sub hx hy hu) hz (by linarith only)

lemma overlap_bound (hh : 0 < H) (hs : 0 ≤ ρ) (ht : ρ ≤ 1)
    (hu : u+u ≤ r/H) (h : μ.mean (missed (ball Γ u)) ≤ ρ) :
    1-3*ρ ≤ overlap μ (ball Γ r) := by
  apply le_trans _ (overlap_min μ (hr.down hh) (U:=ball Γ u)
    (fun _ hx _ hy _ hz => Fine.inside hu hx hy hz) h)
  linarith only [mul_le_mul_of_nonneg_right (hr.lower_core hh hs)
    (sub_nonneg.mpr ht),sq_nonneg ρ,hs]
end Fine

end CZ
end FourTerm

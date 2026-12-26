module

public import FourTermBound.DVCZBuild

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

variable {b' v : ℝ} {J : Step G}

namespace Window
variable (Wn : Window Γ a L H ρ R w r m)
include Wn

lemma setup : Setup Γ a L r m (1/m) := by
  have hm := Wn.span.mp
  refine ⟨Wn.span.scale,Wn.span.big,?_,Wn.reg,Wn.span.copies,by positivity,?_,?_⟩
  · apply (Wn.span.rank Wn.rank).trans
    rw [← pow_mul]
    exact (pow_le_pow_right₀ Wn.span.one (show 7 ≤ 12*9 by decide)).trans
      (le_mul_of_one_le_left (pow_nonneg Wn.span.ap.le _) (by norm_num))
  · exact (div_le_one hm).mpr Wn.span.mo
  rw [mul_one_div,div_self hm.ne']

lemma close : 1/2 ≤ size (ball Γ w) / size (padded Γ w H) :=
  le_trans (by linarith only [Wn.span.tiny]) (Wn.inner.lower Wn.span.hp Wn.span.pos.le)

lemma under : size (ball Γ w) / size (padded Γ w H) ≤ 1 :=
  (div_le_one (Wn.inner.pad_live Wn.span.hp)).mpr (size_mono (Wn.inner.up Wn.span.hp))

lemma almost (hk : k ≤ m) :
    (k:ℝ)*(1-size (ball Γ w)/size (padded Γ w H)) ≤ 1/2 := by
  have hh := Wn.inner.lower Wn.span.hp Wn.span.pos.le
  apply le_trans _ Wn.span.threshold
  apply mul_le_mul (by exact_mod_cast hk) (by linarith only [hh])
    (sub_nonneg.mpr Wn.under) (Nat.cast_nonneg _)

lemma local_alt (hk : k ≤ m) (hc : Margin L (1/m) t k n)
    (hu : 30*u ≤ L/m) (hA : A ⊆ ball Γ w) (hC : C ⊆ ball Γ w)
    (hd : exp (-30*u) ≤ density A (size (ball Γ w)))
    (he : exp (-30*u) ≤ density C (size (ball Γ w))) :
    Usual A C (ball Γ r) (size (ball Γ w)) (size (ball Γ w)/size (padded Γ w H)) t n ∨
    Gain A (size (ball Γ w)) L m Γ r (20000*log a+log m) ∨
    Gain C (size (ball Γ w)) L m Γ r (20000*log a+log m) := by
  have hb := Wn.inner.live
  have hh : exp (-(L/m)) ≤ exp (-30*u) := exp_monotone (by linarith only [hu])
  exact alternative Wn.setup hc (live_of_density ((exp_pos _).trans_le hd) hb.le)
    (live_of_density ((exp_pos _).trans_le he) hb.le) hb
    (size_pos.mp (Wn.inner.pad_live Wn.span.hp)) (hh.trans hd) (hh.trans he)
    (fun _ hx _ hy _ hz => Fine.plus Wn.small hx hy (hA hz))
    (fun _ hx _ hy _ hz => Fine.minus Wn.small hx hy (hC hz))
    Wn.close Wn.under (Wn.almost hk)
end Window

end CZ
end FourTerm

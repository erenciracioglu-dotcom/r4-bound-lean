module

public import FourTermBound.DVCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Integral
open Grid
variable {α β : Type}

/-- Finite averaging functional. No topology or measurability on the domain. -/
structure Mean (α : Type) where
  fn : (α → ℂ) → ℂ
  const : ∀ z, fn (fun _ => z) = z
  add : ∀ f g, fn (fun x => f x + g x) = fn f + fn g
  mul : ∀ z f, fn (fun x => z * f x) = z * fn f
  dom : ∀ f g, (∀ x, ‖f x‖ ≤ (g x).re) → ‖fn f‖ ≤ (fn g).re

namespace Mean
variable {f g : α → ℂ} {r : ℝ}

lemma cap (L : Mean α) (h : ∀ x, ‖f x‖ ≤ r) : ‖L.fn f‖ ≤ r := by
  simpa only [L.const,Complex.ofReal_re] using L.dom f (fun _ => (r:ℂ)) h

lemma sub (L : Mean α) (f g : α → ℂ) :
    L.fn (fun x => f x - g x) = L.fn f - L.fn g := by
  have h := L.add f (fun x => (-1:ℂ) * g x)
  rw [L.mul] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

def point (x : α) : Mean α where
  fn f := f x
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  dom _ _ h := h x

variable [AddCommGroup α]

def translate (L : Mean α) (s : α) (n : ℕ) (hn : 0 < n) : Mean α where
  fn f := cavg (range n) fun i => L.fn fun x => f (x + i • s)
  const z := by simp only [L.const,cavg.const (nonempty_range_iff.mpr hn.ne')]
  add f g := by simp only [L.add,cavg.add]
  mul z f := by simp only [L.mul,cavg.mul]
  dom f g h := by
    apply (cavg.norm_le_avg _ _).trans
    rw [cavg.re]
    exact avg.mono fun _ _ => L.dom _ _ fun _ => h _

def small (L : Mean α) (s : α) (n : ℕ) :=
  ∀ (f : α → ℂ) (r : ℝ), (∀ x, ‖f x‖ ≤ r) →
    ‖L.fn (fun x => f (x+s)) - L.fn f‖ ≤ 2*r/(n:ℝ)

lemma new (L : Mean α) (s : α) (n : ℕ) (hn : 0 < n) : (L.translate s n hn).small s n := by
  intro f r h
  let F (i : ℕ) := L.fn (fun x => f (x+i • s))
  have he : (L.translate s n hn).fn (fun x => f (x+s)) =
      cavg (range n) (fun i => F (i+1)) := by
    simp only [translate,F,succ_nsmul,add_assoc]
  rw [he,show (L.translate s n hn).fn f = cavg (range n) F by rfl,← cavg.sub,
    cavg,sum_range_sub,card_range,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hf (i : ℕ) : ‖F i‖ ≤ r := L.cap fun _ => h _
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (by linarith only [hf n,hf 0])) (Nat.cast_nonneg _)

lemma keep {L : Mean α} {s : α} {n : ℕ} (h : L.small s n) (t : α) (hn : 0 < n) :
    (L.translate t n hn).small s n := by
  intro f r hf
  apply cavg.dist (nonempty_range_iff.mpr hn.ne')
  intro i _
  simpa only [add_right_comm _ s (i • t)] using
    h (fun x => f (x+i • t)) r (fun _ => hf _)

lemma approximate (S : Finset α) (n : ℕ) (hn : 0 < n) : ∃ L : Mean α, ∀ s ∈ S, L.small s n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨point 0,by simp⟩
  | @insert s S hs ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨L.translate s n hn,fun t ht => ?_⟩
    rcases mem_insert.mp ht with rfl|ht
    · exact new _ _ _ _
    · exact keep (hL t ht) s hn

end Mean
end Integral
end FourTerm

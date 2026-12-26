module

public import FourTermBound.DVDCCharges
public import FourTermBound.DVDCMeans
public import FourTermBound.DVDCMasks

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {s : Finset (Fin q)} {i : Fin q} {Y : Fin q → G} {W : G → ℝ} {ρ : ℝ}

variable {σ : ℝ}

variable {H L : ℝ}

variable (hh : 2 ≤ H) (hl : 2 ≤ L)

variable {μ φ : G → ℝ} {χ : G → ℂ}

/-- The positive linear comparison, for the translates of one pair. -/
def GoodPair (H v : ℝ) (g : G → ℝ) :=
  ∀ W, Capped W (exp v) →
    Most (exp (-v)) (fun y => step W g y ≤ (1+H⁻¹)*av W + exp (-v))

def Stable (H L : ℝ) (f : G → ℝ) :=
  Most (exp (-(depth H L)^2)) (fun h => GoodPair H (depth H L) (togetherAt f h))

def Family (μ : G → ℝ) (f : G → ℝ) :=
  f = μ ∨ ∃ χ, Char χ ∧ ∃ i s, f = masked μ (mask χ i s)

omit [Fintype G] in
lemma Capped.pair (hf : Capped f (exp L)) (h : G) : Capped (togetherAt f h) (exp (2*L)) := by
  rw [two_mul,exp_add]
  exact ⟨fun _ => mul_nonneg (hf.1 _) (hf.1 _),
    fun _ => mul_le_mul (hf.2 _) (hf.2 _) (hf.1 _) (exp_pos _).le⟩

include hh hl
lemma Stable.paired (hs : Stable H L f) :
    Paired (order H L) (exp (2*L)) H⁻¹ (exp (-depth H L)) (exp (-(depth H L)^2)) f := by
  apply Most.weaken hs
  intro h hu W hw
  refine (hu W ⟨hw.1,fun x => (hw.2 x).trans (old_cap hh hl)⟩).weaken ?_
  intro x hx
  exact hx.trans (add_le_add_right (depth_small hh hl) _)

lemma Stable.mean (hs : Stable H L f) (hf : Capped f (exp L)) :
    av f ≤ allowance H :=
  (hs.paired hh hl).mean (fees hh hl) (exceptional hh hl) (exp_pos _).le hf.pair

lemma Stable.control (hs : Stable H L f) (hf : Capped f (exp L))
    (ha : 2 - allowance H ≤ av f) : Control (order H L) (allowance H) f :=
  ⟨⟨hf.1,fun x => (hf.2 x).trans (cap_order hh),hs.mean hh hl hf⟩,ha,
    (hs.paired hh hl).grids (fees hh hl) hf.pair⟩

omit hh [Fintype G] in
lemma Family.cap (h : Family μ f) (hm : Capped μ (exp L)) : Capped f (exp L) := by
  rcases h with rfl|⟨χ,hχ,i,s,rfl⟩
  · exact hm
  have hp (x) : 0 ≤ mask χ i s x ∧ mask χ i s x ≤ 1 := by
    have ht := hχ.mask_bound i s x
    constructor <;> linarith only [ht.1,ht.2]
  constructor <;> intro x <;> rw [masked]
  · linarith only [(hp x).2,mul_nonneg (hp x).1 (hm.1 x)]
  have he : 1 ≤ exp L := one_le_exp_iff.mpr (by linarith only [hl])
  linarith only [mul_le_mul_of_nonneg_left (hm.2 x) (hp x).1,
    mul_nonneg (sub_nonneg.mpr (hp x).2) (sub_nonneg.mpr he)]

end DC
end FourTerm

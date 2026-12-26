module

public import FourTermBound.DVDCCyclic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

abbrev interior (J : Box) : Box where
  n := J.n
  H i := J.H i / 32 + 1
  pos _ := Nat.succ_pos _

def core (J : Box) := (interior J).sites.image (project J)

def patch (J : Box) := core J ×ˢ core J

lemma mem_interior (x : Pt J.n) :
    x ∈ (interior J).sites ↔ ∀ i, 0 ≤ x i ∧ x i ≤ ↑(J.H i / 32) := by
  rw [Box.mem]
  apply forall_congr'
  intro i
  simp only [Nat.cast_add,Nat.cast_one]
  omega

lemma interior_in {x : Pt J.n} (h : x ∈ (interior J).sites) : x ∈ J.sites := by
  apply (J.mem _).mpr
  intro i
  have hx := (mem_interior _).mp h i
  have hp := J.pos i
  omega

lemma core_member (h : x ∈ core J) : ∀ i, 0 ≤ read J x i ∧ read J x i ≤ ↑(J.H i / 32) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  rw [read_project (interior_in hu)]
  exact (mem_interior _).mp hu

lemma patch_present (J : Box) : (patch J).Nonempty :=
  let hp : (core J).Nonempty := ⟨_,mem_image_of_mem _ (interior J).origin⟩
  hp.product hp

lemma core_card (J : Box) : (core J).card = ∏ i, (J.H i / 32 + 1) := by
  have hi : Set.InjOn (project J) ((interior J).sites : Set (Pt J.n)) := by
    intro x hx y hy he
    exact (read_project (interior_in hx)).symm.trans
      ((congrArg (read J) he).trans (read_project (interior_in hy)))
  rw [core,card_image_of_injOn hi,Box.card]

lemma core_covers (hj : Sides J N) : Fintype.card (Residue J) ≤ 32^32 * (core J).card := by
  rw [group_size,J.card,core_card]
  have hh := prod_le_prod (s:=univ) (f:=J.H)
    (g:=fun i => 32*(J.H i / 32+1)) (fun i _ => by omega)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hj.dim] using hh

def floorMass : ℝ := 1/32^64

lemma patch_mass (hj : Sides J N) : floorMass ≤ ratio (patch J) := by
  rw [floorMass,ratio,patch,card_product,Fintype.card_prod,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  have he := core_covers hj
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (Nat.mul_le_mul he he)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hi ⊢
  exact hi.trans_eq (by ring)

end DC
end FourTerm

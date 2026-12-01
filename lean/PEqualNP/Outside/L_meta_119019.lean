import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119019.Minor.Model
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
theorem getRep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (getRep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (getRep w i) (getRep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (getRep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extractPlan {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

theorem bRead (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [bRead]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

theorem exeBits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [(((0xaaaaaaaaaaaaaaaa <<< 64 ||| 0xaaaaaaaaaaaaaaaa) <<< 128 ||| (0xaaaaaaaaaaaaaaaa <<< 64 ||| 0xaaaaaaaaaaaaaaaa)) <<< 256 ||| ((0xaaaaaaaaaaaaaaaa <<< 64 ||| 0xaaaaaaaaaaaaaaaa) <<< 128 ||| (0xaaaaaaaaaaaaaaaa <<< 64 ||| 0xaaaaaaaaaaaaaaaa))),(((0xcccccccccccccccc <<< 64 ||| 0xcccccccccccccccc) <<< 128 ||| (0xcccccccccccccccc <<< 64 ||| 0xcccccccccccccccc)) <<< 256 ||| ((0xcccccccccccccccc <<< 64 ||| 0xcccccccccccccccc) <<< 128 ||| (0xcccccccccccccccc <<< 64 ||| 0xcccccccccccccccc))),(((0xf0f0f0f0f0f0f0f0 <<< 64 ||| 0xf0f0f0f0f0f0f0f0) <<< 128 ||| (0xf0f0f0f0f0f0f0f0 <<< 64 ||| 0xf0f0f0f0f0f0f0f0)) <<< 256 ||| ((0xf0f0f0f0f0f0f0f0 <<< 64 ||| 0xf0f0f0f0f0f0f0f0) <<< 128 ||| (0xf0f0f0f0f0f0f0f0 <<< 64 ||| 0xf0f0f0f0f0f0f0f0))),(((0xff00ff00ff00ff00 <<< 64 ||| 0xff00ff00ff00ff00) <<< 128 ||| (0xff00ff00ff00ff00 <<< 64 ||| 0xff00ff00ff00ff00)) <<< 256 ||| ((0xff00ff00ff00ff00 <<< 64 ||| 0xff00ff00ff00ff00) <<< 128 ||| (0xff00ff00ff00ff00 <<< 64 ||| 0xff00ff00ff00ff00))),(((0xffff0000ffff0000 <<< 64 ||| 0xffff0000ffff0000) <<< 128 ||| (0xffff0000ffff0000 <<< 64 ||| 0xffff0000ffff0000)) <<< 256 ||| ((0xffff0000ffff0000 <<< 64 ||| 0xffff0000ffff0000) <<< 128 ||| (0xffff0000ffff0000 <<< 64 ||| 0xffff0000ffff0000))),(((0xffffffff00000000 <<< 64 ||| 0xffffffff00000000) <<< 128 ||| (0xffffffff00000000 <<< 64 ||| 0xffffffff00000000)) <<< 256 ||| ((0xffffffff00000000 <<< 64 ||| 0xffffffff00000000) <<< 128 ||| (0xffffffff00000000 <<< 64 ||| 0xffffffff00000000))),(((0xffffffffffffffff <<< 64 ||| 0x0) <<< 128 ||| (0xffffffffffffffff <<< 64 ||| 0x0)) <<< 256 ||| ((0xffffffffffffffff <<< 64 ||| 0x0) <<< 128 ||| (0xffffffffffffffff <<< 64 ||| 0x0))),(((0xffffffffffffffff <<< 64 ||| 0xffffffffffffffff) <<< 128 ||| 0x0) <<< 256 ||| ((0xffffffffffffffff <<< 64 ||| 0xffffffffffffffff) <<< 128 ||| 0x0)),(((0xffffffffffffffff <<< 64 ||| 0xffffffffffffffff) <<< 128 ||| (0xffffffffffffffff <<< 64 ||| 0xffffffffffffffff)) <<< 256 ||| 0x0)]
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega

abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩

def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he

abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693951
  (n*(n+971)) % 2305843009213693951
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

end PEqualNP.Outside.L_meta_119019.Minor.Model

namespace PEqualNP.Outside.L_meta_119019.Minor
open PEqualNP.Outside.L_meta_119019.Minor.Model
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Atlas := Nat × List Decor × Sig × (Nat → Nat) × (Nat → Nat → Nat) ×
  (Nat → Nat → Nat) × (Nat → Nat → Nat)

def top (g : Atlas) := g.1
def first (g : Atlas) := g.2.1
def target (g : Atlas) := g.2.2.1
def count (g : Atlas) := g.2.2.2.1
def record (g : Atlas) := g.2.2.2.2.1
def tip (g : Atlas) := g.2.2.2.2.2.1
def locate (g : Atlas) := g.2.2.2.2.2.2
def items (g : Atlas) (k i : Nat) : List Decor :=
  let d := top g-k
  let v := record g k i
  selectLive (v >>> (10*d)) (decodeBank d v (first g))
def vals (g : Atlas) (k i : Nat) := (items g k i).map Prod.fst
def roots (g : Atlas) := (first g).map Prod.fst

def SB : Nat := 7

def tips (raw : List Sig) (v : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let b := v % 256
    (b/36,raw.getD (b/6 % 6) zero,raw.getD (b % 6) zero)::tips raw (v >>> 8) n

def deadTest (raw : List Sig) (ws : List Sig) (k hint : Nat) : Bool :=
  let j := min ((hint % 8)-1) 5
  let d := neg (raw.getD j zero)
  let cs := tips raw (hint >>> 6) (hint/8 % 8)
  (makePool true d raw cs).any (fun pool => poolCut true d SB k cs.length pool ws)

def mirrorSteps : List Move := []

def variant (g : Atlas) (code : Nat) (ws : List Sig) : List Sig :=
  if code % 2 == 1 && autoOK (target g) mirrorSteps then ws.map (movedWord mirrorSteps.reverse) else ws

theorem variant_ok {g k ws} (h : Impossible true (target g) k (List.toFinset ws)) (code : Nat) :
    Impossible true (target g) k (variant g code ws).toFinset := by
  unfold variant
  split
  next e =>
    simp only [Bool.and_eq_true] at e
    exact rotate_excluded h _ e.2
  next => exact h

def links (g : Atlas) (k tag : Nat) : List (List Sig) :=
  let code := locate g k tag
  let row := code / 2
  if row < count g k then [variant g code (vals g k row)] else []

def checkRow (g : Atlas) (k i : Nat) : Bool :=
  let ws := items g k i
  let vs := ws.map Prod.fst
  let h := tip g k i
  decide vs.Nodup && !vs.contains (target g) &&
    (if h != 0 then deadTest (roots g) vs k h else
      testAll (k,ws.length,ws,preCov true ws,[],links g (k-1)) ws)

def Ready (g : Atlas) (r s : Fin 152 → Row) :=
  properPairs (target g) r s ∧ (∀ a ∈ first g, faithful r s a) ∧
    ∀ k i, i < count g k → tip g k i ≠ 0 →
      Slice true (roots g) (target g) (neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) SB

theorem checked {g : Atlas} {r s} (ready : Ready g r s) (k : Nat)
    (good : ∀ l ≤ k, ∀ i < count g l, checkRow g l i = true) :
    ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have h := good k (by omega) i hi
    simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at h
    by_cases hn : tip g k i = 0
    · simp only [hn,bne_self_eq_false, Bool.false_eq_true,ite_false] at h
      by_cases hk : k=0
      · subst k
        intro n cap run
        have : n=0 := by omega
        subst n
        have hm : target g ∈ (vals g 0 i).toFinset := run.1 ▸ Finset.mem_singleton_self _
        exact h.1.2 (List.mem_toFinset.mp hm)
      apply node_sound (raw:=roots g) ready.1 _ h.1.1 h.1.2 _ _ h.2
      · intro a ha
        exact decode_faithful _ _ _ _ _ ready.2.1 _ ((selectLive_sub _ _).subset ha)
      · simp
      · intro tag xs hx
        simp only [links] at hx
        split at hx
        next le =>
          obtain rfl := List.mem_singleton.mp hx
          exact variant_ok (ih (k-1) (by omega) (fun l hl => good l (by omega)) _ le) _
        next => simp at hx
    · simp only [bne_iff_ne.mpr hn, ite_true] at h
      have test := h.2
      simp only [deadTest,Option.any_eq_true] at test
      obtain ⟨bank,he,hc⟩ := test
      exact poolCut_sound (ready.2.2 k i hi hn) _ he h.1.1 hc

def segment (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && segment test start n

theorem segmentRange {test start n} (h : segment test start n=true) (i : Nat)
    (lo : start ≤ i) (hi : i<start+n) : test i=true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    simp only [segment,Bool.and_eq_true] at h
    by_cases eq : i=start+n
    · exact eq.symm ▸ h.1
    · exact ih h.2 (lt_of_le_of_ne (Nat.le_of_lt_succ hi) eq)

def blockOK (g : Atlas) (k start n : Nat) := segment (checkRow g k) start n

theorem block_range {g k a n} (h : blockOK g k a n=true) (i : Nat)
    (lo : a ≤ i) (hi : i<a+n) : checkRow g k i=true := segmentRange h i lo hi

def Interval (g : Atlas) (k start n : Nat) := ∀ i : Nat, start ≤ i → i < start+n → checkRow g k i=true
theorem concat {g k a m n} (x : Interval g k a m) (y : Interval g k (a+m) n) :
    Interval g k a (m+n) := by
  intro i lo hi
  by_cases mid : i<a+m
  · exact x i lo mid
  · exact y i (Nat.le_of_not_gt mid) (Nat.add_assoc a m n ▸ hi)

end PEqualNP.Outside.L_meta_119019.Minor

namespace PEqualNP.Outside.L_meta_119019.Minor
open PEqualNP.Outside.L_meta_119019.Minor.Model
def gbK7 : Nat → Nat
  | 0 => 0x1f
  | _ => 0
def gbK6 : Nat → Nat
  | 0 => ((((((0x78000 <<< 64 ||| 0x48000000001c0080) <<< 64 ||| 0x1d000000) <<< 128 ||| (0x444000000980090 <<< 64 ||| 0x4000030000000)) <<< 320 ||| (((0x320000000000 <<< 64 ||| 0xd800a00000) <<< 64 ||| 0x0) <<< 128 ||| (0x9800000 <<< 64 ||| 0x40000))) <<< 576 ||| ((((0xf000 <<< 64 ||| 0x1) <<< 64 ||| 0xc000000001f42000) <<< 128 ||| (0x270000000 <<< 64 ||| 0x0)) <<< 256 ||| ((0x8 <<< 64 ||| 0x4400000005000) <<< 64 ||| 0x25000000e000))) <<< 1216 ||| (((((0xc00000900 <<< 64 ||| 0x0) <<< 64 ||| 0x168c000000000000) <<< 128 ||| (0xd0000580170000 <<< 64 ||| 0x60000000000000)) <<< 320 ||| (((0x4003400000000150 <<< 64 ||| 0x180000000005) <<< 64 ||| 0x0) <<< 128 ||| 0xff43fe43fd43fc43)) <<< 576 ||| ((((0xff42fe42fd42fc42 <<< 64 ||| 0xff32fe32fd32fc32) <<< 64 ||| 0xff41fe41fd41fc41) <<< 128 ||| (0xff31fe31fd31fc31 <<< 64 ||| 0xff21fe21fd21fc21)) <<< 256 ||| ((0xff40fe40fd40fc40 <<< 64 ||| 0xff30fe30fd30fc30) <<< 128 ||| (0xff20fe20fd20fc20 <<< 64 ||| 0xff10fe10fd10fc10)))))
  | _ => 0
def gbK5 : Nat → Nat
  | 0 => (((((((0xa81df53502bea6a0 <<< 64 ||| 0x5f14d40ee29a815c) <<< 128 ||| (0x535037e86a06f50d <<< 64 ||| 0x40bfa92817c52503)) <<< 256 ||| ((0x7e84a06f50940bfa <<< 64 ||| 0x8a817c515037e82a) <<< 128 ||| (0x6f50540fda0281b <<< 64 ||| 0xe40502fca8205f94))) <<< 512 ||| (((0xc40ef298815e5310 <<< 64 ||| 0x2faa6207754c40ae) <<< 128 ||| (0xa9881be431037886 <<< 64 ||| 0x205f94840f729081)) <<< 256 ||| ((0x6e52102faa4207b5 <<< 64 ||| 0x4840b6a90817e511) <<< 128 ||| (0x3eca2205d94440b <<< 64 ||| 0xea8881f551102eaa)))) <<< 1024 ||| ((((0x2205f94040dfa008 <<< 64 ||| 0x1fa401037a80207e) <<< 128 ||| (0x50040bfaa6617e54 <<< 64 ||| 0xcc2faa9985f15330)) <<< 256 ||| ((0xef21e61dd43cc2fc <<< 64 ||| 0xa5985f54b30ef996) <<< 128 ||| (0x61dd32cc2fca3985 <<< 64 ||| 0xf54730ef98e61dd3))) <<< 512 ||| (((0x1cc2fea9185f9523 <<< 64 ||| 0xbeaa4617c548c2f) <<< 128 ||| (0xaa71877d0e30ee21 <<< 64 ||| 0xc617e528c2faa518)) <<< 256 ||| ((0x5f94630bea8c617e <<< 64 ||| 0x508c3f481187e502) <<< 128 ||| (0x30ef98461fb308c2 <<< 64 ||| 0xfea8986fd51309fa))))) <<< 2048 ||| (((((0xa2617e544c2faa89 <<< 64 ||| 0x85f15130de2a2613) <<< 128 ||| (0xc544c3bc86987750 <<< 64 ||| 0xd30bfa92617c524c)) <<< 256 ||| ((0x3be6498774c930bf <<< 64 ||| 0xa8a617c514c3be62) <<< 128 ||| (0x98774c530fd20261 <<< 64 ||| 0xf9404c3f66098778))) <<< 512 ||| (((0xc130bfaa0617e540 <<< 64 ||| 0xc37ca8184f95030b) <<< 128 ||| (0xeaa061bd540c27aa <<< 64 ||| 0x8185f15030bf2986)) <<< 256 ||| ((0x1df430c3b886185f <<< 64 ||| 0x94830f7290616e52) <<< 128 ||| (0xc2faa4187b54830 <<< 64 ||| 0xb6a90617e510c3ec)))) <<< 1024 ||| ((((0xa2185d94430bea88 <<< 64 ||| 0x61f5510c2eaa2185) <<< 128 ||| (0xf94030ef98061fa3 <<< 64 ||| 0xc3ba60187e4c03)) <<< 256 ||| ((0xbfaa6417e54c82f <<< 64 ||| 0xaa9905f15320bfa9) <<< 128 ||| (0xe417e53c82faa790 <<< 64 ||| 0x5f14f20f721641ed))) <<< 512 ||| (((0x42c83dc65907b4cb <<< 64 ||| 0x20bf28e417d51c83) <<< 128 ||| (0xde43907b48720bfa <<< 64 ||| 0xa4417e54882faa91)) <<< 256 ||| ((0x5f15220bfa9c417 <<< 64 ||| 0xe53882faa7105f14) <<< 128 ||| (0xe20bea94417e5188 <<< 64 ||| 0x2faa3107b88620f6)))))) <<< 4096 ||| ((((((0x10c417e50883de41 <<< 64 ||| 0x107ec8220bfaa241) <<< 128 ||| (0x7e54482faa8905f1 <<< 64 ||| 0x5120bfa9a417e534)) <<< 256 ||| ((0x82faa6905f14d20f <<< 64 ||| 0x721241ed42483dc6) <<< 128 ||| (0x4907b4c920bfa8a4 <<< 64 ||| 0x1f751482eea2905f))) <<< 512 ||| (((0x14520fa28a417451 <<< 64 ||| 0x483de42907b48520) <<< 128 ||| (0xfd90241ee20482fe <<< 64 ||| 0xa8105f95020df2a0)) <<< 256 ||| ((0x413e54082faa8106 <<< 64 ||| 0xf550209eaa0417c5) <<< 128 ||| (0x4082fea6105f94c2 <<< 64 ||| 0xef298415e53082f)))) <<< 1024 ||| ((((0xaa6107754c20aea9 <<< 64 ||| 0x8417c53082fca410) <<< 128 ||| (0x5f94420fb2884176 <<< 64 ||| 0x51082faa2107d544)) <<< 256 ||| ((0x20baa8841ee21083 <<< 64 ||| 0xd842105f94020f79) <<< 128 ||| (0x41fa20083da401 <<< 64 ||| 0x7e48020bfaa6217))) <<< 512 ||| (((0xe54c42faa9885f15 <<< 64 ||| 0x310bfa9e217e53c4) <<< 128 ||| (0x2faa7885f14f10bf <<< 64 ||| 0xa96217e52c42faa5)) <<< 256 ||| ((0x885f14b10fb20e21 <<< 64 ||| 0xf541c43ec63887d4) <<< 128 ||| (0xc710fb10e21f521c <<< 64 ||| 0x42fea9085f95210b))))) <<< 2048 ||| (((((0xeaa4217c54842fea <<< 64 ||| 0x7085f94e10bea9c2) <<< 128 ||| (0x17c53842fea5085f <<< 64 ||| 0x94a10bea94217c52)) <<< 256 ||| ((0x842faa3087dc8610 <<< 64 ||| 0xfa10c217e50843f4) <<< 128 ||| (0x41087e48210fb884 <<< 64 ||| 0x21fb10842fea8885))) <<< 512 ||| (((0xf95110beaa2217c5 <<< 64 ||| 0x4442fea6885f94d1) <<< 128 ||| (0xbea9a217c53442f <<< 64 ||| 0xea4887bd4910b7a9)) <<< 256 ||| ((0x2217e52442faa488 <<< 64 ||| 0x5f14910f6292216c) <<< 128 ||| (0x52443ec82887d505 <<< 64 ||| 0x10fb18a21f531443)))) <<< 1024 ||| ((((0xec42887d48510fd1 <<< 64 ||| 0x221f920443f6208) <<< 128 ||| (0x87d84110bfaa0217 <<< 64 ||| 0xe540437ca8084f95)) <<< 256 ||| ((0x10beaa021bd5404 <<< 64 ||| 0x27aa8085f15010bf) <<< 128 ||| (0xa98217e53043bca6 <<< 64 ||| 0x85794c10bea9821))) <<< 512 ||| (((0xdd53042baa6085f1 <<< 64 ||| 0x4c10bfa90217e520) <<< 128 ||| (0x43dca4085b94810b <<< 64 ||| 0xea9021ed52042daa)) <<< 256 ||| ((0x4085f14810bf2882 <<< 64 ||| 0x1f721043e842085f) <<< 128 ||| (0x94010fb88021fa10 <<< 64 ||| 0x43ea20087e44010)))))))
  | 1 => (((((((0xf5350af8a6a16f90 <<< 64 ||| 0xd42de21a85ef4250) <<< 128 ||| (0xb7c84a15fd4542be <<< 64 ||| 0x28a857f5050af8a0)) <<< 256 ||| ((0xa15f95042bf29885 <<< 64 ||| 0x7d5310afca4216fd) <<< 128 ||| (0x842f721085bd421 <<< 64 ||| 0xbda84215f94442b))) <<< 512 ||| (((0xea88857e5010afaa <<< 64 ||| 0x215fd5332bf2a66) <<< 128 ||| (0x57d54ccaf8a99977 <<< 64 ||| 0xd0f32ee21e657e51)) <<< 256 ||| ((0xccbeca3995d94732 <<< 64 ||| 0xbea8e65f551ccaea) <<< 128 ||| (0xa3995f94332bea86 <<< 64 ||| 0x657f548cafca9196)))) <<< 1024 ||| ((((0xf952329f2a4657d5 <<< 64 ||| 0x48cb7aa9194f5523) <<< 128 ||| (0x2be2a4657d538caf <<< 64 ||| 0xca5197b90a32f6a1)) <<< 256 ||| ((0x465df328cbde6519 <<< 64 ||| 0x5f94632bea8c657e) <<< 128 ||| (0x508cafaa1195fd51 <<< 64 ||| 0x32bf2a2657d544ca))) <<< 512 ||| (((0xf8a89977d0d32ee2 <<< 64 ||| 0x1a65ee424cbda849) <<< 128 ||| (0x97bcc932ef192657 <<< 64 ||| 0xf514caf8a2995fd4)) <<< 256 ||| ((0x132be282657f540c <<< 64 ||| 0xafca8195f55032be) <<< 128 ||| (0x2a0657e530cafca4 <<< 64 ||| 0x1977cc832f719065))))) <<< 2048 ||| (((((0xdd320cbda64195f9 <<< 64 ||| 0x4432bea88657e500) <<< 128 ||| (0xcafaa0195f94f41b <<< 64 ||| 0xea9e83be43d07788)) <<< 256 ||| ((0x7a0df94b41f72968 <<< 64 ||| 0x36e52d06faa5a0fb) <<< 128 ||| (0x54b41b6a9683bf42 <<< 64 ||| 0xd077a85a0df94341))) <<< 512 ||| (((0xbea86837d54906fc <<< 64 ||| 0xa720f794e41af29c) <<< 128 ||| (0x837d53907baa720d <<< 64 ||| 0x754e41bf294837d5)) <<< 256 ||| ((0x2906fca320efd064 <<< 64 ||| 0x1fba0c837e50906f) <<< 128 ||| (0xaa120dfd4d41be29 <<< 64 ||| 0xa83be435077886a0)))) <<< 1024 ||| ((((0xdfd4941be29283bf <<< 64 ||| 0x425077a84a0fdd05) <<< 128 ||| (0x41df20a837f50506 <<< 64 ||| 0xf8a0a0df95041bf2)) <<< 256 ||| ((0x98837d53106fca42 <<< 64 ||| 0xdf54841bf28883b) <<< 128 ||| (0xf41107ec8220ef50 <<< 64 ||| 0x441faa08837e5010))) <<< 512 ||| (((0x6faa020dfd5331bf <<< 64 ||| 0x2a6637d54cc6f8a9) <<< 128 ||| (0x98f7d0f31ee21e63 <<< 64 ||| 0x7e52cc7dca598db9)) <<< 256 ||| ((0x4b31bea9663ed52c <<< 64 ||| 0xc6daa598f7ccb31e) <<< 128 ||| (0xe996637e50cc6faa <<< 64 ||| 0x198dfd5231bf2a46)))))) <<< 4096 ||| ((((((0x3be548c67ca918df <<< 64 ||| 0x55231deaa4633d54) <<< 128 ||| (0x8c6f8a918df54e31 <<< 64 ||| 0xbf294637d528c6fc)) <<< 256 ||| ((0xa318fd90631faa0c <<< 64 ||| 0x63df318c7ee6318d) <<< 128 ||| (0xf94231bea84637f5 <<< 64 ||| 0x44c6fca898df5513))) <<< 512 ||| (((0x1be2a263df434c7b <<< 64 ||| 0x88698dfd4931be29) <<< 128 ||| (0x263df324c7ba6498 <<< 64 ||| 0xfd90531faa0a63f7)) <<< 256 ||| ((0x314c7bc6298dfd41 <<< 64 ||| 0x31be282637f540c6) <<< 128 ||| (0xfca818df55031be2 <<< 64 ||| 0xa0637e530c6fca41)))) <<< 1024 ||| ((((0x8df54831bf28863d <<< 64 ||| 0xf310c7ec6218f74c) <<< 128 ||| (0x431fa988637e500c <<< 64 ||| 0x6faa018dfd5321bf)) <<< 256 ||| ((0x2a6437d54c86f8a9 <<< 64 ||| 0x90dfd4f21bf29e43) <<< 128 ||| (0x7d53c86f8a790fd9 <<< 64 ||| 0x721faa0e43f631c))) <<< 512 ||| (((0x87ea6390df94321b <<< 64 ||| 0xea86437f54886fca) <<< 128 ||| (0x910df55221be2a44 <<< 64 ||| 0x37f53886fca710df)) <<< 256 ||| ((0x54e21be29c437d52 <<< 64 ||| 0x887dc8510fb50a21) <<< 128 ||| (0xf719443ed32886fc <<< 64 ||| 0xa310fbc8621fb90c))))) <<< 2048 ||| (((((0x437e50886faa110d <<< 64 ||| 0xfd5121bf2a2437d5) <<< 128 ||| (0x4486f8a890dfd4d2 <<< 64 ||| 0x1bf29a437d53486f)) <<< 256 ||| ((0x8a690fdc8521f710 <<< 64 ||| 0xa437f50486f8a090) <<< 128 ||| (0xdfd5021bf2a043be <<< 64 ||| 0x540867ca810df550))) <<< 512 ||| (((0x21deaa0433d54086 <<< 64 ||| 0xf8a810dfd4c21bf2) <<< 128 ||| (0x9843de53086bca61 <<< 64 ||| 0xdf54c21eea98435)) <<< 256 ||| ((0xd53086f8a610df94 <<< 64 ||| 0x821f721043ed4208) <<< 128 ||| (0x7dc6410fb4c821bf <<< 64 ||| 0x28843f641087ea82)))) <<< 1024 ||| ((((0x10fd8c421fa98843 <<< 64 ||| 0xef21087ec4210fb4) <<< 128 ||| (0x8421fa90843e5210 <<< 64 ||| 0x86fca010fe94021b)) <<< 256 ||| ((0xd280437d50087f2a <<< 64 ||| 0x10de54021bf29e8) <<< 128 ||| (0x17d53d037e87a06f <<< 64 ||| 0x50f40bf296817d52))) <<< 512 ||| (((0xd037e85a06f50b40 <<< 64 ||| 0xbf28e817d51d037e) <<< 128 ||| (0x83a06f50740beaa4 <<< 64 ||| 0x817e53902faa7206)) <<< 256 ||| ((0xf90e40de21c817e5 <<< 64 ||| 0x2902faa5205f9464) <<< 128 ||| (0xbea8c817e509037 <<< 64 ||| 0xe81207ed0240bfa9)))))))
  | 2 => (((((((0x4886301400b1a <<< 64 ||| 0x4870818001100000) <<< 128 ||| (0x217502a64ba0004 <<< 64 ||| 0x2c2d8378263d8674)) <<< 256 ||| ((0xf700000000000 <<< 64 ||| 0x1518383d205) <<< 128 ||| (0xc000000e41ac0011 <<< 64 ||| 0xa1224c0000c33bc0))) <<< 512 ||| (((0x1181b1000a74d01 <<< 64 ||| 0x8d31ea3400039004) <<< 128 ||| (0x8904b00d38800051 <<< 64 ||| 0x80000032d3480000)) <<< 256 ||| ((0x33c2681b2809400 <<< 64 ||| 0x2321) <<< 128 ||| (0x5e000eb19a000000 <<< 64 ||| 0xd60004724f904111)))) <<< 1024 ||| ((((0x92164000004de13 <<< 64 ||| 0xc798805125751b00) <<< 128 ||| (0x76000261d83265 <<< 64 ||| 0x5c0000000029c000)) <<< 256 ||| ((0x4b002117158 <<< 64 ||| 0x490500004fe3b836) <<< 128 ||| (0x800000000000001c <<< 64 ||| 0x6230000543ee2340))) <<< 512 ||| (((0x1161a6000000004 <<< 64 ||| 0x92138001ab4d0000) <<< 128 ||| 0x5140007027d0009e) <<< 256 ||| ((0xc90003048fc0001 <<< 64 ||| 0xd0006cc110000003) <<< 128 ||| (0x8150000000004f0 <<< 64 ||| 0x3dc170ad000000))))) <<< 2048 ||| (((((0x15d0d20700000047 <<< 64 ||| 0x4a0000000000019) <<< 128 ||| (0x40006b0e63f85a0c <<< 64 ||| 0x19223505781929a0)) <<< 256 ||| ((0x1bf3e26a4 <<< 64 ||| 0x8893400000) <<< 128 ||| (0x2281200480000000 <<< 64 ||| 0x2130000006727))) <<< 512 ||| (((0x32d6908001dd0002 <<< 64 ||| 0x5cfc00000079d069) <<< 128 ||| (0xc10003fce1800136 <<< 64 ||| 0x52000000000014b1)) <<< 256 ||| ((0x1630000002b1c953 <<< 64 ||| 0xc00000000106a880) <<< 128 ||| (0x9a000248000003 <<< 64 ||| 0x326f93d000000000)))) <<< 1024 ||| ((((0xc300000098400173 <<< 64 ||| 0x40c5d92726a2668b) <<< 128 ||| (0x11e89c0be6988390 <<< 64 ||| 0xf4b073ced8004e84)) <<< 256 ||| ((0x6cab2a80422d4040 <<< 64 ||| 0x3c81b947442) <<< 128 ||| (0x126 <<< 64 ||| 0x3412b25300))) <<< 512 ||| (((0x1c20000012 <<< 64 ||| 0xa000017000000000) <<< 128 ||| (0x500205401000004 <<< 64 ||| 0x80000000401800)) <<< 256 ||| ((0x70020000000a00 <<< 64 ||| 0x10020060040) <<< 128 ||| (0x4020004008000120 <<< 64 ||| 0x5004004)))))) <<< 4096 ||| ((((((0x280100000405806 <<< 64 ||| 0x60040100000004) <<< 128 ||| (0x4000090000080000 <<< 64 ||| 0xa008110000000)) <<< 256 ||| ((0x80000600e00c000 <<< 64 ||| 0x1a00a0080680000a) <<< 128 ||| (0x200100000401801 <<< 64 ||| 0x80040400000))) <<< 512 ||| (((0x100180600000c0 <<< 64 ||| 0x1c024000000020) <<< 128 ||| (0x20140800301a00c <<< 64 ||| 0x200000e02c00801)) <<< 256 ||| ((0xc0000000600001 <<< 64 ||| 0x8000000000200000) <<< 128 ||| (0x200c018000040 <<< 64 ||| 0x400000002004048)))) <<< 1024 ||| ((((0xa00400801002 <<< 64 ||| 0x100202802) <<< 128 ||| (0x380080000000 <<< 64 ||| 0xc018000040240)) <<< 256 ||| ((0x1000008030000 <<< 64 ||| 0x1001002000024) <<< 128 ||| (0x380000002005002 <<< 64 ||| 0x480001a00))) <<< 512 ||| (((0x8000000060080080 <<< 64 ||| 0x4004004008060120) <<< 128 ||| (0x400002000000070 <<< 64 ||| 0x102201403001000)) <<< 256 ||| ((0x1c0100000201000 <<< 64 ||| 0x200a0300000100) <<< 128 ||| (0x1c008020120100 <<< 64 ||| 0x80e03e010068010))))) <<< 2048 ||| (((((0x204afca5a1df54b <<< 64 ||| 0x43bf28e877d51d0e) <<< 128 ||| (0xfca1a1df54343bea <<< 64 ||| 0xa4877e5390f7e872)) <<< 256 ||| ((0x1f7d0e43bf294877 <<< 64 ||| 0xd5290efca321df54) <<< 128 ||| (0x643bf284877d5090 <<< 64 ||| 0xfbe86a1ef90d43bf))) <<< 512 ||| (((0xa92877c5250efea2 <<< 64 ||| 0xa1df14543bfa8287) <<< 128 ||| (0x7c5050efca821df9 <<< 64 ||| 0x4c43dfa1887de431)) <<< 256 ||| ((0xf7a8621f750c43c <<< 64 ||| 0xea18877e5210fdca) <<< 128 ||| (0x421db94843bea908 <<< 64 ||| 0x7ed5210edaa421df)))) <<< 1024 ||| ((((0x94443fb288877651 <<< 64 ||| 0x10efaa221fd54443) <<< 128 ||| (0xbaa88877e5010ff4 <<< 64 ||| 0xa021de94043bea80)) <<< 256 ||| ((0x87f95010ef2a021d <<< 64 ||| 0xf94f42bea9e85be4) <<< 128 ||| (0x3d0b7887a15f9474 <<< 64 ||| 0x2fb28e857651d0af))) <<< 512 ||| (((0xaa3a17d54742baa8 <<< 64 ||| 0xe857e50d0afaa1a1) <<< 128 ||| (0x5f55242bf29c85de <<< 64 ||| 0x5390abca7215f54e)) <<< 256 ||| ((0x42eea9c855d5390a <<< 64 ||| 0xfca5216fd0a42f7a) <<< 128 ||| (0x14857e5190afaa32 <<< 64 ||| 0x15f94242bea84857)))))))
  | 3 => (((((((0xc80051060146100 <<< 64 ||| 0x4ea3f0aca9605690) <<< 128 ||| (0x669521ec2a8a987 <<< 64 ||| 0xd2b60000023718c5)) <<< 256 ||| ((0x54bc8f005c01c8c2 <<< 64 ||| 0x6e00062c0022a000) <<< 128 ||| (0x5d06c49e48005 <<< 64 ||| 0x177270a844a8ea25))) <<< 512 ||| (((0xa0d85da2d4460947 <<< 64 ||| 0x8311302e1130d54) <<< 128 ||| (0xf88d1080783ec1a0 <<< 64 ||| 0xcd8202025c8f21b0)) <<< 256 ||| ((0xba9c84205143600 <<< 64 ||| 0x1e5204448000d) <<< 128 ||| (0xe3a416ccfa5e4125 <<< 64 ||| 0xec00000000000000)))) <<< 1024 ||| ((((0x153936000 <<< 64 ||| 0x2000000000000) <<< 128 ||| (0x476000001dc04 <<< 64 ||| 0x8000b28000003680)) <<< 256 ||| ((0x751520000 <<< 64 ||| 0x784e7000000000) <<< 128 ||| (0x1241f9 <<< 64 ||| 0x2cc000fe8004ae22))) <<< 512 ||| (((0x8d124b2e00009fa5 <<< 64 ||| 0x230e000350001eaa) <<< 128 ||| (0x60002020008e9110 <<< 64 ||| 0xcc39a528f0000022)) <<< 256 ||| ((0x8645c8452d21d4bf <<< 64 ||| 0x9b93700505080000) <<< 128 ||| (0x691980021c5f0b <<< 64 ||| 0x202333c9e4ff8003))))) <<< 2048 ||| (((((0x22a43f082000294 <<< 64 ||| 0xda8e83e41c4a294b) <<< 128 ||| (0xbc0012d0000f62a <<< 64 ||| 0xd361100000003a00)) <<< 256 ||| ((0xe60000006 <<< 64 ||| 0x94000001fa000001) <<< 128 ||| (0x314b68e08e000000 <<< 64 ||| 0x31ca10000006292f))) <<< 512 ||| (((0x8b400075c7229b3a <<< 64 ||| 0x2000f11881c40000) <<< 128 ||| (0x26b252191419e60 <<< 64 ||| 0x44a1e4)) <<< 256 ||| ((0x23505e0cc00000 <<< 64 ||| 0x11e00074) <<< 128 ||| (0x72c0000 <<< 64 ||| 0x50c00030000000a)))) <<< 1024 ||| ((((0x2c00260000374c89 <<< 64 ||| 0x4400000000000000) <<< 128 ||| (0xbaa052180008c <<< 64 ||| 0x8eb0006544300000)) <<< 256 ||| ((0x3ec3820e1120000 <<< 64 ||| 0xf9eb000000598002) <<< 128 ||| (0x4620474800526a1c <<< 64 ||| 0xfe4fc1cd548f9))) <<< 512 ||| (((0x42222c0010b000a5 <<< 64 ||| 0x4ed0002265b09500) <<< 128 ||| (0x71d500760000 <<< 64 ||| 0x3c00635c209)) <<< 256 ||| ((0x280001fc00143024 <<< 64 ||| 0x1c80005700a) <<< 128 ||| (0xa9018a624d203e1f <<< 64 ||| 0x4918000434020007)))))) <<< 4096 ||| ((((((0x7a84394854932660 <<< 64 ||| 0x4e8f0b0127000944) <<< 128 ||| (0xaf9840006500029f <<< 64 ||| 0x40878c000000f800)) <<< 256 ||| ((0x23053000350002a <<< 64 ||| 0x631c0d0a88000009) <<< 128 ||| (0xdd3183f01c1a4001 <<< 64 ||| 0xdf3f47cc000003aa))) <<< 512 ||| (((0xa48001a200097 <<< 64 ||| 0x9900017) <<< 128 ||| (0xa0c032a7b1600000 <<< 64 ||| 0x780017c4545922b0)) <<< 256 ||| ((0xa4154de0871d89d8 <<< 64 ||| 0xb722e2126c8a6850) <<< 128 ||| (0x3c108a79d32b000 <<< 64 ||| 0x30a000370f)))) <<< 1024 ||| ((((0x4000001320000000 <<< 64 ||| 0xcc0002c2700ff2) <<< 128 ||| (0xb000000f403a000 <<< 64 ||| 0x1d9406298cb)) <<< 256 ||| ((0xc1000000002473d <<< 64 ||| 0xa4d0001713de0004) <<< 128 ||| (0xe800000a08001bb4 <<< 64 ||| 0x3e0000000005aa15))) <<< 512 ||| (((0x2285a0004752a99c <<< 64 ||| 0x414000000774c44e) <<< 128 ||| (0x80006738c0000000 <<< 64 ||| 0x1be0009aa2013e3)) <<< 256 ||| ((0xb400000000000a82 <<< 64 ||| 0x3e000000a31ae000) <<< 128 ||| (0x86a0c0200000c <<< 64 ||| 0xc006a6a80000000))))) <<< 2048 ||| (((((0x5e1ea2760008 <<< 64 ||| 0x200025e320000850) <<< 128 ||| (0x8c400000000000 <<< 64 ||| 0x7d000000)) <<< 256 ||| ((0x1f000000 <<< 64 ||| 0x1b74000000000) <<< 128 ||| (0x35a99d13a280008 <<< 64 ||| 0xbccb94100069c332))) <<< 512 ||| (((0x411e29b4000e538a <<< 64 ||| 0x600000018d25) <<< 128 ||| (0x2801b60000000000 <<< 64 ||| 0x5f8fa9ba41e0000)) <<< 256 ||| ((0x2a0000000 <<< 64 ||| 0x10f062144000) <<< 128 ||| (0x480000009750a125 <<< 64 ||| 0x346000b38000004e)))) <<< 1024 ||| ((((0x4d080023e6d800a7 <<< 64 ||| 0xa70000009) <<< 128 ||| (0x700007a132000000 <<< 64 ||| 0x14729116e)) <<< 256 ||| ((0x5f4bc21d08e5bc9e <<< 64 ||| 0x8ad026364b528f1c) <<< 128 ||| (0xe0180b10a4b25b45 <<< 64 ||| 0xf906000a506e0292))) <<< 512 ||| (((0x106bc1ea972f4848 <<< 64 ||| 0x4a1fb00000000000) <<< 128 ||| (0x9c4588c426ea4 <<< 64 ||| 0x8000a4298550908f)) <<< 256 ||| ((0x80581600e0000000 <<< 64 ||| 0x8f37a4acda2) <<< 128 ||| (0xa54ca640000d80c2 <<< 64 ||| 0x12d4e00015c00000)))))))
  | 4 => (0x452324001050 <<< 64 ||| 0x861218930004f0)
  | _ => 0
def gbK4 : Nat → Nat
  | 0 => (((((((0x514823d64145209 <<< 64 ||| 0x798c514825d63145) <<< 128 ||| (0x20cd990514833564 <<< 64 ||| 0x14520d598c514835)) <<< 256 ||| ((0x56314520d9908514 <<< 64 ||| 0x83654214520d98c8) <<< 128 ||| (0x51483653214520dc <<< 64 ||| 0x580514826e65c852))) <<< 512 ||| (((0xd91472148364514 <<< 64 ||| 0x8520d9146204825e) <<< 128 ||| (0x63d50209758f5408 <<< 64 ||| 0x27661d50209d5875)) <<< 256 ||| ((0x40823d65950208f9 <<< 64 ||| 0x90540825e6315020) <<< 128 ||| (0x9758c540826e6215 <<< 64 ||| 0x209d98454082756)))) <<< 1024 ||| ((((0x1150208f99353082 <<< 64 ||| 0x3d64d4c209d98753) <<< 128 ||| (0x827561d4c209759 <<< 64 ||| 0x6530831e5494c20c)) <<< 256 ||| ((0x7552530831e5454c <<< 64 ||| 0x20c7551530823e64) <<< 128 ||| (0x14c208f590530825 <<< 64 ||| 0xe6314c209b988530))) <<< 512 ||| (((0x82766114c209d584 <<< 64 ||| 0x53083365494420cd) <<< 128 ||| (0x5525108356539442 <<< 64 ||| 0xd554e5108336545)) <<< 256 ||| ((0x4420cd5515108356 <<< 64 ||| 0x5354420d554d5108) <<< 128 ||| (0x26d6588420cb5522 <<< 64 ||| 0x10834d5388420d95))))) <<< 2048 ||| (((((0x46210832d5408420 <<< 64 ||| 0xd354c21083655108) <<< 128 ||| (0x420ba580210832d5 <<< 64 ||| 0x4c8020d354f20083)) <<< 256 ||| ((0x6551c8020dc54620 <<< 64 ||| 0x826f6548020cb55) <<< 128 ||| (0x1200834d5348020b <<< 64 ||| 0x9185200836551480))) <<< 512 ||| (((0x209ed95200837151 <<< 64 ||| 0x480209798f54c425) <<< 128 ||| (0xd63d53109b98a54c <<< 64 ||| 0x426d62953108f993)) <<< 256 ||| ((0x53c423d64d4f109b <<< 64 ||| 0x98a53c426d6294f1) <<< 128 ||| (0x8f99052c423d641 <<< 64 ||| 0x4b109798c52c425d)))) <<< 1024 ||| ((((0x6314b10b558e41c4 <<< 64 ||| 0x2b5648c710d91492) <<< 128 ||| (0x1c425f6355210971 <<< 64 ||| 0x8d548425e6315210)) <<< 256 ||| ((0x9758c548426e6215 <<< 64 ||| 0x2109b588548423f6) <<< 128 ||| (0x454e108f19153842 <<< 64 ||| 0x3e6414e108f59053))) <<< 512 ||| (((0x8426e6214e109b58 <<< 64 ||| 0x8538423e6414a108) <<< 128 ||| (0xf590528425e6314a <<< 64 ||| 0x109758c528436752)) <<< 256 ||| ((0x8610bc58021843e <<< 64 ||| 0x2188210bc185208) <<< 128 ||| (0x43e321482109b98a <<< 64 ||| 0x544426d629511097)))))) <<< 4096 ||| ((((((0xd8d544425c635511 <<< 64 ||| 0x9bd89544426c625) <<< 128 ||| (0x51109b98a534426d <<< 64 ||| 0x6294d108fd915344)) <<< 256 ||| ((0x23c6454d109bd895 <<< 64 ||| 0x34426c6254d109b9) <<< 128 ||| (0x8a52442776154910 <<< 64 ||| 0x8f990524423d6414))) <<< 512 ||| (((0x9109798c524425d6 <<< 64 ||| 0x3149109b99452443) <<< 128 ||| (0x2e6414910cb59052 <<< 64 ||| 0x4434e6314910d358)) <<< 256 ||| ((0xc52443656114910d <<< 64 ||| 0xa58052442d563905) <<< 128 ||| (0x10d914a414427465 <<< 64 ||| 0x50510d914941442b)))) <<< 1024 ||| ((((0x5648c510d914a314 <<< 64 ||| 0x4274654c510d9149) <<< 128 ||| (0x31442766588510d9 <<< 64 ||| 0x14a2144274654851)) <<< 256 ||| ((0xd91492144368528 <<< 64 ||| 0x8110f88862044278) <<< 128 ||| (0x6548110f84852044 <<< 64 ||| 0x36452841109798f5))) <<< 512 ||| (((0x40425d63d50109b9 <<< 64 ||| 0x8b540426d62d5010) <<< 128 ||| (0x8f596540423e6415 <<< 64 ||| 0x109798c540425d6)) <<< 256 ||| ((0x3150109b98854042 <<< 64 ||| 0x6d62150109d98454) <<< 128 ||| (0x423e64d4c108f59 <<< 64 ||| 0x3530426e62d4c109))))) <<< 2048 ||| (((((0xb58b530425d6594c <<< 64 ||| 0x10c7952530431d54) <<< 128 ||| (0x94c10c7951530431 <<< 64 ||| 0xd5454c108f990530)) <<< 256 ||| ((0x423d6414c109798c <<< 64 ||| 0x530426e6214c109b) <<< 128 ||| (0x58853042766114c1 <<< 64 ||| 0x8f993520423d64d))) <<< 512 ||| (((0x48109798f520425d <<< 64 ||| 0x63d48109b5965204) <<< 128 ||| (0x32e5494810cb5525 <<< 64 ||| 0x20434e5394810d35)) <<< 256 ||| ((0x4e520432e5454810 <<< 64 ||| 0xcb551520434e5354) <<< 128 ||| (0x810d354d52043646 <<< 64 ||| 0x1548108f99052042)))) <<< 1024 ||| ((((0x3d64148109798c52 <<< 64 ||| 0x425d63148109b98) <<< 128 ||| (0x8520427661148109 <<< 64 ||| 0xe980520427565c84)) <<< 256 ||| ((0x10cd553210435553 <<< 64 ||| 0xc8410d954b210427) <<< 128 ||| (0x56508410cd550210 <<< 64 ||| 0x43555308410d9548))) <<< 512 ||| (((0x21042f16008410cd <<< 64 ||| 0x553100435553c401) <<< 128 ||| (0xd954b1004279658 <<< 64 ||| 0x4010da54a1004277)) <<< 256 ||| ((0x6544010cd5511004 <<< 64 ||| 0x3555344010b91891) <<< 128 ||| (0x436552440109ed <<< 64 ||| 0x9510043695244010)))))))
  | 1 => (((((((0x873a5454021ce551 <<< 64 ||| 0x500875a5354021d6) <<< 128 ||| (0x54d50087e1215402 <<< 64 ||| 0x1da9095008769425)) <<< 256 ||| ((0x4021da8c95008769 <<< 64 ||| 0x3254021dc9055008) <<< 128 ||| (0x7714154021dc8c55 <<< 64 ||| 0x87713154021dac))) <<< 512 ||| (((0x8550087722154021 <<< 64 ||| 0xda48550087712154) <<< 128 ||| (0x21d8485500865e6 <<< 64 ||| 0x394b409758e52d02)) <<< 256 ||| ((0xb561d0b409798e51 <<< 64 ||| 0xd025d6394740ab58) <<< 128 ||| (0xb41d02b96010e409 <<< 64 ||| 0xdd8552902746154a)))) <<< 1024 ||| ((((0x409bd89519026c62 <<< 64 ||| 0x546409b988535026) <<< 128 ||| (0xd6214d409d984535 <<< 64 ||| 0x2756114d40d3988)) <<< 256 ||| ((0x535034d6214d40d5 <<< 64 ||| 0x98453503556114d4) <<< 128 ||| (0xd6580535023e65d <<< 64 ||| 0xd40c714f435031c))) <<< 512 ||| (((0x5350d40c714f4250 <<< 64 ||| 0x2b561d0940c714d4) <<< 128 ||| (0x25031c53d0540ab5 <<< 64 ||| 0x8b415031c5350540)) <<< 256 ||| ((0xc714e405023d6590 <<< 64 ||| 0xc40c754e431031d5) <<< 128 ||| (0x310c40ae58043103 <<< 64 ||| 0x4e5394840d354e52))))) <<< 2048 ||| (((((0x1034e5354840d354 <<< 64 ||| 0xd521032e4354840c) <<< 128 ||| (0xb10d521035653944 <<< 64 ||| 0x40d554e511036652)) <<< 256 ||| ((0x94440d954a511035 <<< 64 ||| 0x65354440d554d511) <<< 128 ||| (0x3665254440d9549 <<< 64 ||| 0x51103364354440cd))) <<< 512 ||| (((0x10d511031d53d004 <<< 64 ||| 0xcb54b401033551d) <<< 128 ||| (0x40d654e401023f <<< 64 ||| 0x6550040a718d4010)) <<< 256 ||| ((0x31d5350040cb5494 <<< 64 ||| 0x1033551500409ed) <<< 128 ||| (0x9540103595350040 <<< 64 ||| 0x9b98854cc26d6215)))) <<< 1024 ||| ((((0x3309d98454cc2756 <<< 64 ||| 0x115330c715143cc2) <<< 128 ||| (0x3e6494b308f59252 <<< 64 ||| 0xcc2d561ccb308f99)) <<< 256 ||| ((0x251cc23d6494730b <<< 64 ||| 0x358b31cc26e62152) <<< 128 ||| (0x309b588548c27661 <<< 64 ||| 0x152309d584548c31))) <<< 512 ||| (((0xf5410e30b6580438 <<< 64 ||| 0xc2776154a309d185) <<< 128 ||| (0x528c26f62546309b <<< 64 ||| 0x189518c398439023)) <<< 256 ||| ((0xb618d408c39b435 <<< 64 ||| 0x2308f992544c25f) <<< 128 ||| (0x63551309b988544c <<< 64 ||| 0x26d62151309d9845)))))) <<< 4096 ||| ((((((0x44c27561151308f9 <<< 64 ||| 0x94544c31d6315130) <<< 128 ||| (0xcb988544c32d6215 <<< 64 ||| 0x130cd984544c3356)) <<< 256 ||| ((0x115130ce580544c2 <<< 64 ||| 0x5e6590d30c715243) <<< 128 ||| (0x4c25c6550d30c715 <<< 64 ||| 0x1434c31c54cc930b))) <<< 512 ||| (((0x5587324c31c544c9 <<< 64 ||| 0x30c7153314c2cd62) <<< 128 ||| (0xcc530c7151314c33 <<< 64 ||| 0x85490130e690e404)) <<< 256 ||| ((0xc2786550130e650d <<< 64 ||| 0x404c31c548c1309b) <<< 128 ||| (0x98b540c26d62d503 <<< 64 ||| 0x9d987540c27561d)))) <<< 1024 ||| ((((0x50308f596540c31c <<< 64 ||| 0x63550308f990540c) <<< 128 ||| (0x25e63150309b9885 <<< 64 ||| 0x40c26d62150309d9)) <<< 256 ||| ((0x84540c2756115030 <<< 64 ||| 0x9e980540c25d65d0) <<< 128 ||| (0xc30c7553430c25d6 <<< 64 ||| 0x510c30c7550430c2))) <<< 512 ||| (((0xd96010c30cb95252 <<< 64 ||| 0xc32d5494830cb95) <<< 128 ||| (0x1520c32d5454830d <<< 64 ||| 0x3d0d520c34c43548)) <<< 256 ||| ((0x30cd952510c33554 <<< 64 ||| 0x94430d994a510c36) <<< 128 ||| (0x55294430cd951510 <<< 64 ||| 0xc3355454430d9949))))) <<< 2048 ||| (((((0x510c3655254430d5 <<< 64 ||| 0xd0d510c354435443) <<< 128 ||| (0xc7553300c34d52c <<< 64 ||| 0xc030d5547300c339)) <<< 256 ||| ((0x548c03097d95300c <<< 64 ||| 0x29c644c030c75513) <<< 128 ||| (0xc34d524c030d55 <<< 64 ||| 0x45300c27b654c030))) <<< 512 ||| (((0xce551300c25e63d5 <<< 64 ||| 0x3209758f54c82766) <<< 128 ||| (0x1953209d58654c82 <<< 64 ||| 0x3e64d4f208f59353)) <<< 256 ||| ((0xc82766194f209d58 <<< 64 ||| 0x653c82cd6390b20a) <<< 128 ||| (0xb59232c825f63552 <<< 64 ||| 0x209718d548825e63)))) <<< 1024 ||| ((((0x152209758c548827 <<< 64 ||| 0x661152209d584548) <<< 128 ||| (0x823f6454e208f191 <<< 64 ||| 0x538823e6414e208f)) <<< 256 ||| ((0x59053882766114e2 <<< 64 ||| 0x9d58453882e9600) <<< 128 ||| (0x86209d9865448275 <<< 64 ||| 0x619512097d8d5448))) <<< 512 ||| (((0x25c63551209dd855 <<< 64 ||| 0x44827461551209d9) <<< 128 ||| (0x8653482756194d20 <<< 64 ||| 0x8fd91534823c6454)) <<< 256 ||| ((0xd209dd8553482746 <<< 64 ||| 0x154d20b358e42482) <<< 128 ||| (0x6c6550920ab59232 <<< 64 ||| 0x4826c654c9208f99)))))))
  | 2 => (((((((0x6494732cd59251cc <<< 64 ||| 0xb574354732d510d5) <<< 128 ||| (0x1cca7661952329d5 <<< 64 ||| 0x86548cb2e6295232)) <<< 256 ||| ((0xcd986548cb356195 <<< 64 ||| 0x232cb951428cb1e5) <<< 128 ||| (0x4cca32b9987328ca <<< 64 ||| 0x7661951329d58654))) <<< 512 ||| (((0x4ca5e65d0d32c755 <<< 64 ||| 0x434cace6210d32b) <<< 128 ||| (0x5584434cad96010d <<< 64 ||| 0x32b398e424ca6c65)) <<< 256 ||| ((0x50932e310d424cae <<< 64 ||| 0x661cc932a7992324) <<< 128 ||| (0xca3e64141328f590 <<< 64 ||| 0x504ca7661141329d)))) <<< 1024 ||| ((((0x584504ca5e63d503 <<< 64 ||| 0x29b988540ca76611) <<< 128 ||| (0x50329d584540ca7a <<< 64 ||| 0x60150329e580540c)) <<< 256 ||| ((0xa3e64948328f5925 <<< 64 ||| 0x20ca5f654c8329bd) <<< 128 ||| (0x95320cb1d5310f41 <<< 64 ||| 0xab58843d06b96010))) <<< 512 ||| (((0xf419798e52d065d6 <<< 64 ||| 0x394b41d398e52d07) <<< 128 ||| (0x4d6394b41cb90d52 <<< 64 ||| 0xd072c4354b41cb94)) <<< 256 ||| ((0x942d066e6294e419 <<< 64 ||| 0xb58a539074e6294e) <<< 128 ||| (0x41d358a539075661 <<< 64 ||| 0x94e41c794f41906e))))) <<< 2048 ||| (((((0x662d0641ab588435 <<< 64 ||| 0x6b66110d41ae580) <<< 128 ||| (0x43506b661d0941b9 <<< 64 ||| 0x98b415069e639054)) <<< 256 ||| ((0x19798c505065d631 <<< 64 ||| 0x41419b988505066d) <<< 128 ||| (0x62141418fd954110 <<< 64 ||| 0x67765504419b98b5))) <<< 512 ||| (((0x4cc66d62d53319b9 <<< 64 ||| 0x8854cc66d6215331) <<< 128 ||| (0x9e98054cc6796015 <<< 64 ||| 0x331c755043cc6cd6)) <<< 256 ||| ((0x210f31b658043cc6 <<< 64 ||| 0x3e6494b318f59252) <<< 128 ||| (0xcc72e6494b31cb59 <<< 64 ||| 0x252cc74f4354b31d)))) <<< 1024 ||| ((((0x310d52cc74e524cb <<< 64 ||| 0x319b98a548c66d62) <<< 128 ||| (0x95231cb98a548c72 <<< 64 ||| 0xd6295231cd986548)) <<< 256 ||| ((0xc7365450631c7953 <<< 64 ||| 0x318c6e662cc6319b) <<< 128 ||| (0x98a544c66d629513 <<< 64 ||| 0x197997434c71d541))) <<< 512 ||| (((0xd31b3588434c6d6 <<< 64 ||| 0x6110d31b6580434c) <<< 128 ||| (0x6d661cc931b598e4 <<< 64 ||| 0x14c6746550531e51)) <<< 256 ||| ((0xd414c6e662cc531 <<< 64 ||| 0xa7992314c63e6414) <<< 128 ||| (0x1318f590504c66e6 <<< 64 ||| 0x2141319b588504c6)))))) <<< 4096 ||| ((((((0x5e63d50319b98854 <<< 64 ||| 0xc66d62150319d98) <<< 128 ||| (0x4540c67a60150319 <<< 64 ||| 0xe580540c63e64944)) <<< 256 ||| ((0x318f592510c65f65 <<< 64 ||| 0x4c4319dd95310c65) <<< 128 ||| (0xe63d53219758f54c <<< 64 ||| 0x863e64d4f218f593))) <<< 512 ||| (((0x53c86d56390721ad <<< 64 ||| 0x59231c865e63d522) <<< 128 ||| (0x19758f548863e64d <<< 64 ||| 0x4e218f59353886cd)) <<< 256 ||| ((0x6390a21ab5923288 <<< 64 ||| 0x65e63d51219758f5) <<< 128 ||| (0x44866d62951219d5 <<< 64 ||| 0x86544863e64d4d21)))) <<< 1024 ||| ((((0x8f593534866d6294 <<< 64 ||| 0xd219d586534863e6) <<< 128 ||| (0x4141218f59050486 <<< 64 ||| 0x5e63141219758c50)) <<< 256 ||| ((0x4865e63d50219758 <<< 64 ||| 0xf540867a60d50219) <<< 128 ||| (0xe583540863d65950 <<< 64 ||| 0x21cb98a540873661))) <<< 512 ||| (((0x950218f990540865 <<< 64 ||| 0xe63150219758c540) <<< 128 ||| (0x867a60150219e580 <<< 64 ||| 0x540863e64d4c218f)) <<< 256 ||| ((0x593530867a60d4c2 <<< 64 ||| 0x19e583530865d659) <<< 128 ||| (0x4c21c7952530871d <<< 64 ||| 0x5494c21d398a5308))))) <<< 2048 ||| (((((0x7566194c21c79515 <<< 64 ||| 0x30871d5454c218f9) <<< 128 ||| (0x90530863d6414c21 <<< 64 ||| 0x9798c530867a6014)) <<< 256 ||| ((0xc219e580530866d6 <<< 64 ||| 0x590821b358e42087) <<< 128 ||| (0x4d5390821b958642 <<< 64 ||| 0x872e5450821d354))) <<< 512 ||| (((0xd420866d658c821a <<< 64 ||| 0xb592320872d548c8) <<< 128 ||| (0x21b9586320872d54 <<< 64 ||| 0x4c821d394d320867)) <<< 256 ||| ((0x56590421b558e410 <<< 64 ||| 0x87555390421b958a) <<< 128 ||| (0x41087365450421d5 <<< 64 ||| 0x54d41087a5425042)))) <<< 1024 ||| ((((0x19d59631086b5648 <<< 64 ||| 0xc421cd55231086e5) <<< 128 ||| (0x628c421cd5513108 <<< 64 ||| 0x756534c421f14c93)) <<< 256 ||| ((0x1086e562884219bd <<< 64 ||| 0x9521086776548421) <<< 128 ||| (0xb9d9521087676548 <<< 64 ||| 0x421b9d9121086e56))) <<< 512 ||| (((0x448421e995121087 <<< 64 ||| 0xa55448421b9d8d21) <<< 128 ||| (0x86e56348421f194 <<< 64 ||| 0xd21087c55348421b)) <<< 256 ||| ((0x9181210873a54940 <<< 64 ||| 0x21ce552500875a53) <<< 128 ||| (0x94021d654e50087e <<< 64 ||| 0x12194021d9485500)))))))
  | 3 => (((((((0x208e273000b3c100 <<< 64 ||| 0x3f800000) <<< 128 ||| 0x460da0000000000) <<< 256 ||| ((0xa000002c44820000 <<< 64 ||| 0x278af0e11064) <<< 128 ||| (0x5400108a40106afc <<< 64 ||| 0x5d04a1d200000000))) <<< 512 ||| (((0x898550d9354a9 <<< 64 ||| 0x518a152503780000) <<< 128 ||| (0xae1840 <<< 64 ||| 0x6c000000)) <<< 256 ||| ((0x32c00000000000 <<< 64 ||| 0xd434e99400) <<< 128 ||| 0x1311c40b80000))) <<< 1024 ||| ((((0x13e000800002270 <<< 64 ||| 0xa000015412c000) <<< 128 ||| (0x5380000000161000 <<< 64 ||| 0x7bc1e28951e00)) <<< 256 ||| ((0x2860000000000 <<< 64 ||| 0x3d0000000000) <<< 128 ||| (0xf108b000000000 <<< 64 ||| 0x4d800000000))) <<< 512 ||| (((0x2b000 <<< 64 ||| 0x2c60000000000000) <<< 128 ||| (0x5d53c91b0000000 <<< 64 ||| 0x0)) <<< 256 ||| ((0x2c3000000002c5 <<< 64 ||| 0x20c08416) <<< 64 ||| 0xc000000000000016)))) <<< 2048 ||| (((((0x28a0000023f2cc0 <<< 64 ||| 0x542000002) <<< 128 ||| (0x300007c80025603a <<< 64 ||| 0x704f980000080040)) <<< 256 ||| ((0x4010 <<< 64 ||| 0x400001800c0) <<< 64 ||| 0x400400800001400)) <<< 512 ||| (((0x40000040000 <<< 64 ||| 0x400000) <<< 128 ||| 0x0) <<< 192 ||| ((0x2c00000000000000 <<< 64 ||| 0x400000c) <<< 64 ||| 0x40040))) <<< 1024 ||| ((((0xc00000000 <<< 64 ||| 0x8004000000000) <<< 128 ||| (0x40000040 <<< 64 ||| 0x400000000000001)) <<< 256 ||| ((0xc004000000004000 <<< 64 ||| 0x40000000040080) <<< 128 ||| (0x800000000000 <<< 64 ||| 0x400003400000000c))) <<< 512 ||| (((0x80000000 <<< 64 ||| 0x400000400000) <<< 128 ||| (0x4000008014004008 <<< 64 ||| 0x40000000000000)) <<< 256 ||| ((0x1000000400 <<< 64 ||| 0x8004008000) <<< 128 ||| (0xc0000000000000 <<< 64 ||| 0x800000000000)))))) <<< 4032 ||| ((((((0xc004008004000000 <<< 64 ||| 0x40080100080000) <<< 128 ||| (0x800800000 <<< 64 ||| 0x400000400000c000)) <<< 256 ||| ((0x80080000000 <<< 64 ||| 0x400) <<< 128 ||| (0x8000008000000008 <<< 64 ||| 0x400c0000000000))) <<< 512 ||| (((0xc00c00001c00800 <<< 64 ||| 0x4010000) <<< 128 ||| (0x400c0040000 <<< 64 ||| 0x800000)) <<< 256 ||| ((0x8000000 <<< 64 ||| 0xc0000080000) <<< 128 ||| (0x1000000401000 <<< 64 ||| 0x4)))) <<< 1024 ||| ((((0x40080027661d49 <<< 64 ||| 0x439d5875250e6e62) <<< 128 ||| (0xd45439b58b5150e6 <<< 64 ||| 0xe62141439b588505)) <<< 256 ||| ((0xe7661141439d584 <<< 64 ||| 0x5050e9d6490c438f) <<< 128 ||| (0xd954310e5f6550c4 <<< 64 ||| 0x3a7d954310f1f655))) <<< 512 ||| (((0xc43a7d894310e9f <<< 64 ||| 0x6150c43a71814310) <<< 128 ||| (0xf8d4394843e350d5 <<< 64 ||| 0x210f954394443d99)) <<< 256 ||| ((0x4a5110f655294443 <<< 64 ||| 0xe550d5110f665254) <<< 128 ||| (0x443d95495110f994 <<< 64 ||| 0x394043da94a5010f))))) <<< 1984 ||| (((((0x695294043dc94650 <<< 64 ||| 0x10f715194043c750) <<< 128 ||| (0xd5010f994354043d <<< 64 ||| 0xa9495010f6952540)) <<< 256 ||| ((0x43dc9455010f7151 <<< 64 ||| 0x54043ced0d5010f5) <<< 128 ||| (0xa4354043ce50d501 <<< 64 ||| 0xf594354043c650d))) <<< 512 ||| (((0x5010f1d5310f42ad <<< 64 ||| 0x58443d0ab96010f4) <<< 128 ||| (0x29798e51d0a5d639 <<< 64 ||| 0x4742d598e51d0b55)) <<< 256 ||| ((0x6394742cd90d51d0 <<< 64 ||| 0xb3443547429d9865) <<< 128 ||| (0x390a756194e42d39 <<< 64 ||| 0x8a5390b566194e42)))) <<< 960 ||| ((((0xd55865390b1e53d0 <<< 64 ||| 0xa42b99874290aae6) <<< 128 ||| (0x210d42ad5844350a <<< 64 ||| 0xb96010d42b998742)) <<< 256 ||| ((0x50a9e63909429798 <<< 64 ||| 0xc5050a5d63141429) <<< 128 ||| (0xd9845050a7561141 <<< 64 ||| 0x428fd954210a6f65))) <<< 448 ||| (((0x508429d98754cca7 <<< 64 ||| 0x561d53329d98454c) <<< 128 ||| (0xca7561153329e980 <<< 64 ||| 0x54cca796015332c7)) <<< 192 ||| ((0x55043ccad56110f3 <<< 64 ||| 0x2b658043cca3e649) <<< 64 ||| 0x47328f59251ccb36))))))
  | 4 => (((((((0x5a8000ad00000 <<< 64 ||| 0x3193d0ac7e14) <<< 128 ||| (0x808f032798e69d90 <<< 64 ||| 0x2c400000000000)) <<< 256 ||| ((0x1d600000000000 <<< 64 ||| 0x1943b) <<< 128 ||| (0x4000002207f40028 <<< 64 ||| 0x500054c0000053c0))) <<< 512 ||| (((0xe8000001ba000000 <<< 64 ||| 0x4d2) <<< 128 ||| (0x15c0002a00000148 <<< 64 ||| 0x80023e3180000000)) <<< 256 ||| ((0x1f80011 <<< 64 ||| 0x10000000010d0003) <<< 128 ||| (0xc000000000518038 <<< 64 ||| 0x16b)))) <<< 1024 ||| ((((0x8d80000000000 <<< 64 ||| 0x678bd80) <<< 128 ||| (0x2660000 <<< 64 ||| 0x818000)) <<< 256 ||| ((0x17200000000352 <<< 64 ||| 0x11851000000) <<< 128 ||| (0x3002c00012b00 <<< 64 ||| 0x20a7850))) <<< 512 ||| (((0x200012a000c38004 <<< 64 ||| 0x2e00000000066348) <<< 128 ||| (0x11500000000000 <<< 64 ||| 0xa00000000)) <<< 256 ||| ((0x13f8000005c40000 <<< 64 ||| 0x10e8a60000) <<< 128 ||| (0x2a2000000000 <<< 64 ||| 0x0))))) <<< 2048 ||| (((((0x10e18e00000 <<< 64 ||| 0x1bc0002d40012f00) <<< 128 ||| (0x220009c8b <<< 64 ||| 0x6000000000000000)) <<< 256 ||| ((0x200 <<< 64 ||| 0xc2000) <<< 128 ||| (0x37a9b400000182a5 <<< 64 ||| 0x80024b0000000015))) <<< 512 ||| (((0x5246000000000020 <<< 64 ||| 0x8b800000000ee9) <<< 128 ||| (0x4c00068000000000 <<< 64 ||| 0xa540000000000000)) <<< 256 ||| ((0x13080000 <<< 64 ||| 0x494002030005f05) <<< 128 ||| (0x4000000000688000 <<< 64 ||| 0x4a4000000003cc)))) <<< 1024 ||| ((((0x621301400000254 <<< 64 ||| 0xba420001be00000) <<< 128 ||| (0x1cf000000002a <<< 64 ||| 0xd000338002334d80)) <<< 256 ||| ((0x3b0000 <<< 64 ||| 0x10531ac9000) <<< 128 ||| 0x3c)) <<< 512 ||| (((0xe0014c1f43380000 <<< 64 ||| 0xa5c000000) <<< 128 ||| 0x6b400000) <<< 256 ||| (0x374444000b70000 <<< 64 ||| 0x146853000134000))))) <<< 4096 ||| ((((((0xbe800000 <<< 64 ||| 0x13400000) <<< 128 ||| (0x30c9f0ea0f800 <<< 64 ||| 0x0)) <<< 256 ||| ((0x250000000016d2 <<< 64 ||| 0x4227000000000294) <<< 128 ||| (0x2000000000cea2e <<< 64 ||| 0x4510344aa7))) <<< 512 ||| (((0x4000000000000000 <<< 64 ||| 0x880b18001660) <<< 128 ||| (0x155000000000000 <<< 64 ||| 0x4b077d06931000)) <<< 256 ||| ((0x16392d07a93000 <<< 64 ||| 0x3bc8c80000f00) <<< 128 ||| (0x1491ac0000000 <<< 64 ||| 0x3d857ce58000)))) <<< 1024 ||| ((((0x2164f46c4 <<< 64 ||| 0xdb80000000000000) <<< 128 ||| (0x17e0000000000000 <<< 64 ||| 0x11180056c2604280)) <<< 256 ||| ((0x3d60 <<< 64 ||| 0x2f0000a4000) <<< 128 ||| 0xa000000039c00)) <<< 512 ||| (((0x2640 <<< 64 ||| 0x0) <<< 128 ||| (0xbe468 <<< 64 ||| 0x5a600000000)) <<< 192 ||| ((0x216adc0000000096 <<< 64 ||| 0x4000000000010480) <<< 64 ||| 0x410f680048e3)))) <<< 2048 ||| (((((0xd800000000000001 <<< 64 ||| 0x1943600000000000) <<< 128 ||| (0x770005dc00 <<< 64 ||| 0xc400)) <<< 256 ||| ((0x1c4000000000000 <<< 64 ||| 0x0) <<< 128 ||| (0x918 <<< 64 ||| 0x0))) <<< 512 ||| (((0x19b00038 <<< 64 ||| 0xd380000a80000000) <<< 128 ||| 0x43cda8) <<< 256 ||| ((0x2209a86b000 <<< 64 ||| 0x1079f100000000) <<< 128 ||| (0x3f20000000045 <<< 64 ||| 0xe000058000000000)))) <<< 1024 ||| ((((0x6b87b9da3 <<< 64 ||| 0x5e00000000000000) <<< 128 ||| (0x3fc3c813875 <<< 64 ||| 0x3765e0360e500000)) <<< 256 ||| ((0x4800000041c0000 <<< 64 ||| 0xa40000) <<< 128 ||| (0xf80 <<< 64 ||| 0xb200000000000548))) <<< 512 ||| (((0x8f00000000108 <<< 64 ||| 0xfb0000000015900) <<< 128 ||| (0x14d0000000012 <<< 64 ||| 0xe000000000000324)) <<< 256 ||| ((0x1004800000000248 <<< 64 ||| 0x6c00038a0000022d) <<< 128 ||| (0x19855600 <<< 64 ||| 0x0)))))))
  | 5 => (((((((0xb700019e00050229 <<< 64 ||| 0x4865d6500000000) <<< 128 ||| (0x998000000000000 <<< 64 ||| 0x3)) <<< 256 ||| ((0xfc00000000000000 <<< 64 ||| 0x264000) <<< 128 ||| (0x8700028700000000 <<< 64 ||| 0x1c30360000000009))) <<< 512 ||| (((0x27293d80000019c0 <<< 64 ||| 0x124000000000004) <<< 128 ||| (0xd600000000000000 <<< 64 ||| 0x1c00000)) <<< 256 ||| ((0x53 <<< 64 ||| 0x4a70000000000000) <<< 128 ||| (0x14a0000 <<< 64 ||| 0x0)))) <<< 1024 ||| ((((0x1b88e1c800110 <<< 64 ||| 0x80010e0000000000) <<< 128 ||| (0x5040255 <<< 64 ||| 0xd800000000000000)) <<< 256 ||| ((0x48000050000af8 <<< 64 ||| 0x6026a21200000000) <<< 128 ||| (0x404ae00000000000 <<< 64 ||| 0x7e80006))) <<< 448 ||| (((0x5000001579880000 <<< 64 ||| 0x134000000000001) <<< 128 ||| (0x8c062640ed800000 <<< 64 ||| 0x7103f00000000)) <<< 192 ||| ((0x17900 <<< 64 ||| 0x1d60000) <<< 64 ||| 0x2ae000000000910)))) <<< 2048 ||| (((((0x3c60ce91d7096521 <<< 64 ||| 0x2aa4a54cb04e7101) <<< 128 ||| (0x5725249ba054721e <<< 64 ||| 0xc10a8447c234f700)) <<< 256 ||| ((0x9d0000000000 <<< 64 ||| 0x1290) <<< 128 ||| (0xc00000000 <<< 64 ||| 0x4d000))) <<< 512 ||| (((0x28 <<< 64 ||| 0x46ccfb0020008d45) <<< 128 ||| (0xc0fa322160c68000 <<< 64 ||| 0x144001)) <<< 256 ||| ((0x6900000000000000 <<< 64 ||| 0x57468c0019a00000) <<< 128 ||| (0x15ea5d49c5ccbd00 <<< 64 ||| 0x0)))) <<< 1024 ||| ((((0x70bf <<< 64 ||| 0x9d12285100000000) <<< 128 ||| (0x1c21780 <<< 64 ||| 0x1132)) <<< 192 ||| ((0x8c000000005169b8 <<< 64 ||| 0x6e) <<< 64 ||| 0x93c000005a000)) <<< 448 ||| (((0x2c00000 <<< 64 ||| 0x1580002d8001) <<< 64 ||| 0xb200037000000000) <<< 192 ||| ((0xd40000000053c00 <<< 64 ||| 0x5880000000) <<< 64 ||| 0xb))))) <<< 4096 ||| ((((((0xa1b8000000000000 <<< 64 ||| 0x4b000000000001) <<< 128 ||| (0x3880000000000000 <<< 64 ||| 0x20100000)) <<< 256 ||| ((0x10f8000007f00000 <<< 64 ||| 0x0) <<< 128 ||| 0x0)) <<< 512 ||| (((0x27d0000011e00000 <<< 64 ||| 0x0) <<< 128 ||| (0x1058000 <<< 64 ||| 0x9000000000000000)) <<< 192 ||| (0xf24a8001e500000 <<< 64 ||| 0x3200))) <<< 1024 ||| ((((0x8d0fa8000005 <<< 64 ||| 0xa400000000a50000) <<< 128 ||| (0x37e4c000000034 <<< 64 ||| 0xa11d0664fc00000)) <<< 256 ||| ((0x2ba000000ef00 <<< 64 ||| 0x168000000000000) <<< 128 ||| (0x4ec0012b8bc1 <<< 64 ||| 0xdc8ac0016f312000))) <<< 512 ||| (((0x9700033e000c1086 <<< 64 ||| 0x4ea0010380000000) <<< 128 ||| (0x880000000 <<< 64 ||| 0xa38002c80)) <<< 256 ||| ((0x168 <<< 64 ||| 0x6000073000116000) <<< 128 ||| (0x6d00000055800000 <<< 64 ||| 0x1d40000880000))))) <<< 2048 ||| (((((0x24c000938000 <<< 64 ||| 0x46130000000002b4) <<< 128 ||| (0x43c58400000 <<< 64 ||| 0xf48000002d)) <<< 256 ||| ((0x4b60b00000 <<< 64 ||| 0x684000001b40) <<< 128 ||| (0x41c000000 <<< 64 ||| 0xb8000000))) <<< 512 ||| (((0xf000000000 <<< 64 ||| 0x4500000000000) <<< 128 ||| (0x8605e8000000000 <<< 64 ||| 0x1a60000000003b0)) <<< 256 ||| ((0x37c73000000001 <<< 64 ||| 0x120000008f4000f5) <<< 128 ||| (0x15001000000 <<< 64 ||| 0x0)))) <<< 960 ||| ((((0x150000 <<< 64 ||| 0x32c3c0) <<< 128 ||| (0x348 <<< 64 ||| 0x4980000000000)) <<< 256 ||| ((0xd71420000000000 <<< 64 ||| 0x10a0000000) <<< 128 ||| (0x360000ab0001 <<< 64 ||| 0x360000000003028c))) <<< 448 ||| (((0xc0800 <<< 64 ||| 0x19a0003080000010) <<< 128 ||| (0xc000000004fc0000 <<< 64 ||| 0xc0000000003)) <<< 192 ||| ((0x405d8000aa000000 <<< 64 ||| 0x0) <<< 64 ||| 0x7300000000))))))
  | 6 => (((((((0xfbab0000000000 <<< 64 ||| 0x17c00000000000) <<< 64 ||| 0x1f40027809e50c00) <<< 192 ||| ((0xd20000013908 <<< 64 ||| 0xe001220000001f91) <<< 64 ||| 0xb800000000001fb3)) <<< 384 ||| (((0x1e000c5870000570 <<< 64 ||| 0x6b00055200000000) <<< 64 ||| 0x14e09d00000) <<< 192 ||| ((0x1498003aa000bb06 <<< 64 ||| 0x811800000000104a) <<< 64 ||| 0x6c40800070000000))) <<< 768 ||| ((((0x1160004a6 <<< 64 ||| 0x7602c8a900099cc7) <<< 64 ||| 0x21208a000c50004b) <<< 192 ||| ((0xc968000001f2000e <<< 64 ||| 0x300015e5f8000e80) <<< 64 ||| 0x2240013b53e000)) <<< 384 ||| (((0x1dc07227c00000 <<< 64 ||| 0x7400000000000) <<< 64 ||| 0x0) <<< 192 ||| ((0x1 <<< 64 ||| 0xbcb2800000000098) <<< 64 ||| 0x10c000)))) <<< 1536 ||| (((((0x66400 <<< 64 ||| 0x3d00000) <<< 64 ||| 0x12103e0000000) <<< 192 ||| ((0x1a8270d50 <<< 64 ||| 0xa0c00000000100) <<< 64 ||| 0x600000000000)) <<< 384 ||| (((0xf80000000000000 <<< 64 ||| 0xb34a58e) <<< 64 ||| 0x0) <<< 192 ||| ((0x2b6001640 <<< 64 ||| 0x5c000fd190) <<< 64 ||| 0x3b00035000000))) <<< 768 ||| ((((0x1241a52d <<< 64 ||| 0x689450000000000) <<< 64 ||| 0x1570) <<< 192 ||| ((0xf2000000000 <<< 64 ||| 0xf180049200000000) <<< 64 ||| 0x9140000000000)) <<< 384 ||| (((0xa04a800 <<< 64 ||| 0x0) <<< 64 ||| 0x0) <<< 192 ||| ((0xca800000 <<< 64 ||| 0x0) <<< 64 ||| 0x1ea1860000000000))))) <<< 3008 ||| ((((((0x3253 <<< 64 ||| 0x78002a2000001940) <<< 64 ||| 0x9800000000850) <<< 192 ||| ((0x80000000a3800141 <<< 64 ||| 0x264b3) <<< 64 ||| 0x8000000008e0002a)) <<< 384 ||| (((0x30005c8000cc0000 <<< 64 ||| 0x170) <<< 64 ||| 0x9400000000000000) <<< 192 ||| ((0x7010500000000000 <<< 64 ||| 0xa) <<< 64 ||| 0x40000000012e000f))) <<< 768 ||| ((((0x40000000d0000000 <<< 64 ||| 0xe400054e000) <<< 64 ||| 0x7c00102) <<< 192 ||| ((0x35664c00000000ad <<< 64 ||| 0x4001c7000000001b) <<< 64 ||| 0x9000000629b60005)) <<< 384 ||| (((0xa80007200034d591 <<< 64 ||| 0x9200057800000000) <<< 64 ||| 0x13b80000000128) <<< 192 ||| ((0x8000000000000000 <<< 64 ||| 0x0) <<< 64 ||| 0x0)))) <<< 1472 ||| (((((0x168800000000 <<< 64 ||| 0x7f05124400000000) <<< 64 ||| 0x2240015400000054) <<< 192 ||| ((0x8002190009801580 <<< 64 ||| 0x49a000000000000) <<< 64 ||| 0x0)) <<< 384 ||| (((0x3fe00000185562 <<< 64 ||| 0xacc3a16721a05800) <<< 64 ||| 0x0) <<< 192 ||| ((0x68000000012 <<< 64 ||| 0x18000004e8000000) <<< 64 ||| 0x0))) <<< 704 ||| ((((0x14c8001b60000000 <<< 64 ||| 0x0) <<< 64 ||| 0x1660002709415a0) <<< 128 ||| (0x1e20000025f000 <<< 64 ||| 0x156b2c00)) <<< 256 ||| ((0x278000000007243 <<< 64 ||| 0x10000004740023b0) <<< 64 ||| 0xe9800000210)))))
  | _ => 0
def gbK3 : Nat → Nat
  | 0 => (((((((0x192b078d80059a <<< 64 ||| 0x1a89a6a4b1278031) <<< 128 ||| (0x800c80af0a2582b0 <<< 64 ||| 0xa29e180920038c14)) <<< 192 ||| ((0x14988b2186a2100f <<< 64 ||| 0x1280260d0027) <<< 64 ||| 0x717001d)) <<< 384 ||| (((0x8632801b2e9c8008 <<< 64 ||| 0x9e802a800000002d) <<< 64 ||| 0x20ac9f8e00299699) <<< 192 ||| ((0x83080b92001123a9 <<< 64 ||| 0x1581951782048030) <<< 64 ||| 0x210000000001))) <<< 832 ||| ((((0x50eafa81bac0000 <<< 64 ||| 0x11800000001380) <<< 128 ||| (0x10800000232d8025 <<< 64 ||| 0x1f1c1d132404288a)) <<< 192 ||| ((0xb2002e0000000000 <<< 64 ||| 0x2a00162b8f80c5c0) <<< 64 ||| 0x8008c002418100c0)) <<< 384 ||| (((0x40c441000000 <<< 64 ||| 0x80404081c0008040) <<< 64 ||| 0xc00102c48264) <<< 192 ||| ((0xab8ec4a1887235cb <<< 64 ||| 0x6150c4391ae43028) <<< 64 ||| 0x621c95711814310f)))) <<< 1600 ||| (((((0x82a1aa4a8887c250 <<< 64 ||| 0xe5254043e1286a92) <<< 128 ||| (0xa021f11439455010 <<< 64 ||| 0xf88a1aa2a8087461)) <<< 192 ||| ((0xd94354043a36e4a1 <<< 64 ||| 0xaa021d1b7150d501) <<< 64 ||| 0xf0ca9ac021e854c)) <<< 384 ||| (((0x5c04354742c32a8b <<< 64 ||| 0x87995517010d51) <<< 64 ||| 0xccb0caa2c021a656) <<< 192 ||| ((0x15c44350932b12e0 <<< 64 ||| 0x21a8499619535804) <<< 64 ||| 0x3d0694b8086a9683))) <<< 768 ||| ((((0x865516010f31a92e <<< 64 ||| 0x21aa598e1954580) <<< 64 ||| 0x434c6c2b9086a0a6) <<< 192 ||| ((0x3645c04350531e0a <<< 64 ||| 0xa6a128210f05544c) <<< 64 ||| 0x93108662b9ec8908)) <<< 384 ||| (((0x43295d36348421e0 <<< 64 ||| 0xaa8a9a4210ca5741) <<< 64 ||| 0x812108662b98c090) <<< 192 ||| ((0x843c89512154021e <<< 64 ||| 0x42a890aa010f4253) <<< 64 ||| 0x48550087a0a9a42a))))) <<< 3200 ||| ((((((0x8043525ce4254021 <<< 64 ||| 0xac2e3212a010d297) <<< 128 ||| (0x48c950086b0b8c64 <<< 64 ||| 0xa8043545ce415402)) <<< 192 ||| ((0x1ac2e520aa010f21 <<< 64 ||| 0x425055008698ba46) <<< 64 ||| 0x2a8043585ca31540)) <<< 384 ||| (((0x21e826498aa010d6 <<< 64 ||| 0x7648550086b1ba2) <<< 64 ||| 0x42a8043585d12154) <<< 192 ||| ((0x21ac6e690aa010d <<< 64 ||| 0x61734855008722b1) <<< 64 ||| 0x2c229a8192589601))) <<< 768 ||| ((((0x4d40ca2c2b00a6a0 <<< 64 ||| 0x6145358742503062) <<< 64 ||| 0x9ac5a0a814a5c043) <<< 192 ||| ((0x54840a62e021aa22 <<< 64 ||| 0x60c63549401030a) <<< 64 ||| 0x31aa2a008186d516)) <<< 384 ||| (((0x10e30934eda1a81 <<< 64 ||| 0x1862562584544c30) <<< 64 ||| 0xcb1ac02a2618a589) <<< 192 ||| ((0x6015130c62c2b00a <<< 64 ||| 0x89861454587324c3) <<< 64 ||| 0x62a2c598a61469d)))) <<< 1600 ||| (((((0x64390130c30caa1a <<< 64 ||| 0x809861954580430c) <<< 128 ||| (0x2a4b8086a9061545 <<< 64 ||| 0xc04354430838ecaa)) <<< 192 ||| ((0x2601860c64549300 <<< 64 ||| 0xc30a322a29806185) <<< 64 ||| 0x5916314520a8ae72)) <<< 384 ||| (((0x10a290525748c851 <<< 64 ||| 0x48318b22c028a419) <<< 64 ||| 0x458d6014520c52a8) <<< 192 ||| ((0xb004210649535802 <<< 64 ||| 0x108312aa0c290041) <<< 64 ||| 0x9154c6148020cc6a))) <<< 768 ||| ((((0x4b0043084e276c85 <<< 64 ||| 0x2084306b22c62922) <<< 64 ||| 0x18a5916014910c92) <<< 192 ||| ((0xc6b00a4886616158 <<< 64 ||| 0x5244322b18a520a) <<< 64 ||| 0x2189590528c510ac)) <<< 384 ||| (((0x4eb10c4088660654 <<< 64 ||| 0x852044318aa2c010) <<< 64 ||| 0x8219454d6008410c) <<< 192 ||| ((0xc2a4b00420862554 <<< 64 ||| 0x1891004322a98c48) <<< 64 ||| 0x8021191d95244010))))))
  | _ => 0
def gbK2 : Nat → Nat
  | 0 => ((((0xa2e00004 <<< 64 ||| 0x608c0000909821d9) <<< 64 ||| 0x4354043911811d94) <<< 128 ||| (0x35404391181dc943 <<< 64 ||| 0x5404390982dc5435)) <<< 256 ||| ((0x4043921841d92154 <<< 64 ||| 0x21941831d921540) <<< 128 ||| (0x2194183dd1215402 <<< 64 ||| 0x192184dcd2154021)))
  | _ => 0
def gbN (k : Nat) : Nat :=
  match k with
  | 7 => 1
  | 6 => 40
  | 5 => 682
  | 4 => 725
  | 3 => 102
  | 2 => 8
  | _ => 0
def gbR (k i : Nat) : Nat :=
  match k with
  | 7 => packedAt gbK7 (i*5) 5
  | 6 => packedAt gbK6 (i*16) 16
  | 5 => packedAt gbK5 (i*27) 27
  | 4 => packedAt gbK4 (i*38) 38
  | 3 => packedAt gbK3 (i*49) 49
  | 2 => packedAt gbK2 (i*60) 60
  | _ => 0
def gbI (k h : Nat) : Nat :=
  match k with
  | 7 => packedAt gbK7 (6+((h/1+packedAt gbK7 (5+(h % 1)*1) 1) % 2)*1) 1
  | 6 => packedAt gbK6 (744+((h/13+packedAt gbK6 (640+(h % 13)*8) 8) % 247)*7) 7
  | 5 => packedAt gbK5 (20911+((h/227+packedAt gbK5 (18414+(h % 227)*11) 11) % 1089)*11) 11
  | 4 => packedAt gbK4 (30442+((h/241+packedAt gbK4 (27550+(h % 241)*12) 12) % 2253)*11) 11
  | 3 => packedAt gbK3 (5270+((h/34+packedAt gbK3 (4998+(h % 34)*8) 8) % 148)*8) 8
  | 2 => packedAt gbK2 (488+((h/2+packedAt gbK2 (480+(h % 2)*4) 4) % 14)*4) 4
  | _ => 0
def gbPos : Nat → Bits
  | 0 => ((0x1e3e3c <<< 64 ||| 0x7ffc7ffe3f0c6383) <<< 64 ||| 0x1ffc7ff83f00f3cf)
  | 1 => ((0x1fc03f <<< 64 ||| 0x8e3f8e3fc7f07c03) <<< 64 ||| 0xe38f8e3fc7334d33)
  | 2 => ((0xe0003f <<< 64 ||| 0xf03ff03ff8ff8003) <<< 64 ||| 0xfc0ff03ff8c38e3c)
  | 3 => ((0xffffc0 <<< 64 ||| 0x3fffc000fffffc) <<< 64 ||| 0xfffc000fc0fc0)
  | 4 => ((0xffffff <<< 64 ||| 0xffc0000000ffffff) <<< 64 ||| 0xfff0000000fff000)
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => ((0x20044 <<< 64 ||| 0x4000040000080) <<< 64 ||| 0x480120800001045)
  | 1 => ((0xc41489 <<< 64 ||| 0x4449285408506429) <<< 64 ||| 0x2124849286314512)
  | 2 => ((0x1a912 <<< 64 ||| 0x289244a801ac8052) <<< 64 ||| 0x4849212530c28a28)
  | 3 => ((0x488c03 <<< 64 ||| 0x2520240c92352918) <<< 64 ||| 0xe498192540f80)
  | 4 => ((0x913020 <<< 64 ||| 0x4803493124ca5263) <<< 64 ||| 0x9260000624abe000)
  | _ => 0
def gbAtlas : Atlas := ⟨7,rawDecor 31 gbPos gbNeg, (((0xffeaeae8ffeaeae8 <<< 64 ||| 0xffeaeae8ffeaeae8) <<< 128 ||| (0xffeaeae8ffeaeae8 <<< 64 ||| 0xffeaeae8ffeaeae8)) <<< 256 ||| ((0xffeaeae8ffeaeae8 <<< 64 ||| 0xffeaeae8ffeaeae8) <<< 128 ||| (0xffeaeae8ffeaeae8 <<< 64 ||| 0xffeaeae8ffeaeae8))), gbN, gbR, (fun _ _ => 0), gbI⟩
end PEqualNP.Outside.L_meta_119019.Minor
namespace PEqualNP.Outside.L_meta_119019.Minor
open PEqualNP.Outside.L_meta_119019.Minor.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_2_0 : Interval gbAtlas 2 0 8 := block_range (n:=8) (by decide +kernel)
theorem allgb_2 : Interval gbAtlas 2 0 8 := bgb_2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_0 : Interval gbAtlas 3 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_32 : Interval gbAtlas 3 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_64 : Interval gbAtlas 3 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_3_96 : Interval gbAtlas 3 96 6 := block_range (n:=6) (by decide +kernel)
theorem allgb_3 : Interval gbAtlas 3 0 102 := (concat (concat bgb_3_0 bgb_3_32) (concat bgb_3_64 bgb_3_96))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_0 : Interval gbAtlas 4 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_32 : Interval gbAtlas 4 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_64 : Interval gbAtlas 4 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_96 : Interval gbAtlas 4 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_128 : Interval gbAtlas 4 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_160 : Interval gbAtlas 4 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_192 : Interval gbAtlas 4 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_224 : Interval gbAtlas 4 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_256 : Interval gbAtlas 4 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_288 : Interval gbAtlas 4 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_320 : Interval gbAtlas 4 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_352 : Interval gbAtlas 4 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_384 : Interval gbAtlas 4 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_416 : Interval gbAtlas 4 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_448 : Interval gbAtlas 4 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_480 : Interval gbAtlas 4 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_512 : Interval gbAtlas 4 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_544 : Interval gbAtlas 4 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_576 : Interval gbAtlas 4 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_608 : Interval gbAtlas 4 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_640 : Interval gbAtlas 4 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_672 : Interval gbAtlas 4 672 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_4_704 : Interval gbAtlas 4 704 21 := block_range (n:=21) (by decide +kernel)
theorem allgb_4 : Interval gbAtlas 4 0 725 := (concat (concat (concat (concat bgb_4_0 bgb_4_32) (concat bgb_4_64 (concat bgb_4_96 bgb_4_128))) (concat (concat bgb_4_160 (concat bgb_4_192 bgb_4_224)) (concat bgb_4_256 (concat bgb_4_288 bgb_4_320)))) (concat (concat (concat bgb_4_352 (concat bgb_4_384 bgb_4_416)) (concat bgb_4_448 (concat bgb_4_480 bgb_4_512))) (concat (concat bgb_4_544 (concat bgb_4_576 bgb_4_608)) (concat bgb_4_640 (concat bgb_4_672 bgb_4_704)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_0 : Interval gbAtlas 5 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_32 : Interval gbAtlas 5 32 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_64 : Interval gbAtlas 5 64 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_96 : Interval gbAtlas 5 96 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_128 : Interval gbAtlas 5 128 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_160 : Interval gbAtlas 5 160 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_192 : Interval gbAtlas 5 192 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_224 : Interval gbAtlas 5 224 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_256 : Interval gbAtlas 5 256 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_288 : Interval gbAtlas 5 288 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_320 : Interval gbAtlas 5 320 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_352 : Interval gbAtlas 5 352 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_384 : Interval gbAtlas 5 384 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_416 : Interval gbAtlas 5 416 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_448 : Interval gbAtlas 5 448 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_480 : Interval gbAtlas 5 480 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_512 : Interval gbAtlas 5 512 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_544 : Interval gbAtlas 5 544 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_576 : Interval gbAtlas 5 576 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_608 : Interval gbAtlas 5 608 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_640 : Interval gbAtlas 5 640 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_5_672 : Interval gbAtlas 5 672 10 := block_range (n:=10) (by decide +kernel)
theorem allgb_5 : Interval gbAtlas 5 0 682 := (concat (concat (concat (concat bgb_5_0 bgb_5_32) (concat bgb_5_64 (concat bgb_5_96 bgb_5_128))) (concat (concat bgb_5_160 (concat bgb_5_192 bgb_5_224)) (concat bgb_5_256 (concat bgb_5_288 bgb_5_320)))) (concat (concat (concat bgb_5_352 bgb_5_384) (concat bgb_5_416 (concat bgb_5_448 bgb_5_480))) (concat (concat bgb_5_512 (concat bgb_5_544 bgb_5_576)) (concat bgb_5_608 (concat bgb_5_640 bgb_5_672)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_0 : Interval gbAtlas 6 0 32 := block_range (n:=32) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_6_32 : Interval gbAtlas 6 32 8 := block_range (n:=8) (by decide +kernel)
theorem allgb_6 : Interval gbAtlas 6 0 40 := (concat bgb_6_0 bgb_6_32)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bgb_7_0 : Interval gbAtlas 7 0 1 := block_range (n:=1) (by decide +kernel)
theorem allgb_7 : Interval gbAtlas 7 0 1 := bgb_7_0
theorem allgb : ∀ k ≤ 7, ∀ i < count gbAtlas k, checkRow gbAtlas k i = true := by
  intro k hk i hi
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact allgb_2 i (by omega) hi
  · exact allgb_3 i (by omega) hi
  · exact allgb_4 i (by omega) hi
  · exact allgb_5 i (by omega) hi
  · exact allgb_6 i (by omega) hi
  · exact allgb_7 i (by omega) hi
def Complete (g : Atlas) := ∀ k ≤ top g, ∀ i < count g k, checkRow g k i = true
theorem frozen {g : Atlas} {p n} (ready : Ready g p n) (complete : Complete g)
    (atRoot : vals g (top g) 0 = roots g) (row : 0 < count g (top g))
    (xs : List (Sig × Row × Row)) (pr : proper (target g))
    (test : checkEssential (target g) (roots g) xs=true) (names : xs.map Prod.fst=roots g) :
    Lower true (roots g) (target g) (top g+1) := by
  apply lower_impossible pr (essential_plain test).1 (essential_plain test).2
  · intro a ha
    exact essential_ok test a (List.mem_toFinset.mpr (names ▸ ha))
  · rw [←atRoot]
    exact checked ready _ complete 0 row

theorem boundgb (cert : Complete gbAtlas) : Lower true (roots gbAtlas) (target gbAtlas) 8 := by
  have ready : Ready gbAtlas (asRow gbPos) (asRow gbNeg) := by
    refine ⟨?_,raw_faithful _ _ _,?_⟩
    · unfold properPairs; decide +kernel
    · intro k i _ hn; exact False.elim (hn rfl)
  exact frozen ready cert (by decide +kernel) (by decide) [(inputs.getD 0 zero, 2, 3),(inputs.getD 1 zero, 1, 3),(inputs.getD 2 zero, 1, 5),(inputs.getD 3 zero, 1, 9),(inputs.getD 4 zero, 1, 17)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
def fullRoots : List Sig := [inputs.getD 5 zero,inputs.getD 6 zero,inputs.getD 2 zero,inputs.getD 4 zero,inputs.getD 1 zero,inputs.getD 3 zero,inputs.getD 0 zero]
def fullWord : Sig := (((0xffeeffeeffeeffec <<< 64 ||| 0xffeeffeeffeaeae8) <<< 128 ||| (0xffeeffeeffeeffec <<< 64 ||| 0xffeeffeeffeaeae8)) <<< 256 ||| ((0xffeeffeeffeeffec <<< 64 ||| 0xffeeffeeffeaeae8) <<< 128 ||| (0xffeeffeeffeeffec <<< 64 ||| 0xffeeffeeffeaeae8)))
theorem fullBound (certgb : Complete gbAtlas) : Lower true fullRoots fullWord 10 := by
  have low := boundgb certgb
  have lift := lift_ok (u:=true) (ms:=fixRows 96 0) (raw:=fullRoots) (T:=fullWord) (xs:=[(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,2,66)]) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low
  have hc : ((([(inputs.getD 5 zero,1,33),(inputs.getD 6 zero,2,66)] : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = 2 := by decide +kernel
  rw [hc] at lift
  exact lift
def posted (x : Fin 7 → Bool) := decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)
def sample7 (r : Row) (i : Fin 7) := bit r (fullRoots.getD i.val zero)
theorem table7 : ∀ r, posted (sample7 r) = bit r fullWord := by decide +kernel
theorem raw7 : List.ofFn (fun i : Fin 7 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval7 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample7 r) = fullRoots.map (bit r) := by rw [←raw7,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample7 r)).trans (table7 r)
theorem binaryLower (low : Lower true fullRoots fullWord 10)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 10 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval7 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_119019.Minor.Model.Repr at out
  rw [nrm_id (by decide +kernel : bit 0 fullWord=false)] at out
  obtain ⟨k,S,hk,run,sub⟩ := extractPlan gs fullRoots legal (by simp) pg (out.resolve_right (fun h => h pg))
  rw [nrm_map (by decide +kernel : fullRoots.all plainWord=true)] at sub
  have rr := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have supplied : supply true (fullRoots.map observe) (S.toList.map observe) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q,B,hr,hit,hq⟩ := contraction (observe_proper pg) rr _ Reach.start supplied
  have bound := low q B hr hit
  omega

def mono : List Gate := [⟨.or,[0,3]⟩,⟨.or,[5,6]⟩,⟨.and,[7,8]⟩,⟨.or,[1,6]⟩,⟨.or,[4,5]⟩,⟨.and,[10,11]⟩,⟨.or,[0,2]⟩,⟨.or,[4,6]⟩,⟨.and,[13,14]⟩,⟨.or,[9,12]⟩,⟨.or,[16,15]⟩]
theorem monoShape : ∀ g ∈ mono, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 := by simp [mono]
theorem monoEval : ∀ x, Circuit.eval ⟨mono,17⟩ (List.ofFn x)=posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord 10) : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o legal _ correct
  by_cases clean : ∀ g ∈ gs, g.op ≠ GateOp.not
  · refine ⟨gs,o,?_,Nat.le_refl _,correct⟩
    intro g hg
    obtain ⟨op,len⟩ := legal g hg
    exact ⟨op.elim Or.inl (fun h => Or.inr (h.resolve_right (clean g hg))),len⟩
  · push Not at clean
    obtain ⟨a,ha,hop⟩ := clean
    have lo := binaryLower low gs o (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using legal) correct
    have less : gs.countP (fun g => !isNot g) < gs.length := by
      by_contra! bad
      have e := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot,hop] at e
    exact ⟨mono,17,monoShape,by change 11 ≤ gs.length; omega,monoEval⟩
end PEqualNP.Outside.L_meta_119019.Minor

namespace PEqualNP.Outside.L_meta_119019.Minor
open PEqualNP.Outside.L_meta_119019.Minor in
theorem predecessor : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  solve (fullBound allgb)

end PEqualNP.Outside.L_meta_119019.Minor

namespace PEqualNP.Outside.L_meta_119019.TwinRestriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def gateValue (values : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => values.getD i false)

private def evalGates (gs : List Gate) (values : List Bool) : List Bool :=
  gs.foldl (fun values g => values ++ [gateValue values g]) values

def inverter (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

private def zeroReader (pin : ℕ) (g : Gate) : Bool := match g.op with
  | .and | .or => g.inputs.contains pin
  | _ => false

private def rewire (nilRef : ℕ) (refs : List ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map fun i => refs.getD i nilRef⟩

private def aliasRef (pin nilRef : ℕ) (refs : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | .or =>
    match g.inputs.filter (· != pin) with
    | [] => nilRef
    | i :: _ => refs.getD i nilRef
  | _ => nilRef

private def restrictGates (pin nilRef next : ℕ) (refs : List ℕ) :
    List Gate → List Gate × List ℕ
  | [] => ([], refs)
  | g :: gs =>
    if zeroReader pin g then
      restrictGates pin nilRef next (refs ++ [aliasRef pin nilRef refs g]) gs
    else
      let tail := restrictGates pin nilRef (next+1) (refs ++ [next]) gs
      (rewire nilRef refs g :: tail.1, tail.2)

private theorem snoc_read {α : Type*} (xs : List α) (a d : α) (i : ℕ) :
    (xs ++ [a]).getD i d = if i = xs.length then a else xs.getD i d := by
  by_cases hi : i < xs.length
  · rw [List.getD_append _ _ _ _ hi, if_neg (Nat.ne_of_lt hi)]
  · by_cases he : i = xs.length
    · subst i
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
      simp
    · have hlen : (xs ++ [a]).length ≤ i := by simp; omega
      rw [if_neg he, List.getD_eq_default _ _ hlen, List.getD_eq_default _ _ (by omega)]

private def Trace (nilRef : ℕ) (refs : List ℕ) (orig reduced : List Bool) : Prop :=
  refs.length = orig.length ∧
    (∀ r ∈ refs, r < reduced.length ∨ r = nilRef) ∧
    ∀ i, orig.getD i false = reduced.getD (refs.getD i nilRef) false

private theorem traced_ref {nilRef : ℕ} {refs : List ℕ} {orig reduced : List Bool}
    (h : Trace nilRef refs orig reduced) (i : ℕ) :
    refs.getD i nilRef < reduced.length ∨ refs.getD i nilRef = nilRef := by
  by_cases hi : i < refs.length
  · rw [List.getD_eq_get refs nilRef (⟨i, hi⟩ : Fin refs.length)]
    exact h.2.1 _ (List.get_mem _ _)
  · rw [List.getD_eq_default refs nilRef (by omega)]
    exact Or.inr rfl

private theorem extend_trace {nilRef slot : ℕ} {refs : List ℕ}
    {orig reduced extended : List Bool} {b : Bool}
    (h : Trace nilRef refs orig reduced) (len : reduced.length ≤ extended.length)
    (hn : extended.length ≤ nilRef)
    (keep : ∀ i < reduced.length, extended.getD i false = reduced.getD i false)
    (hs : slot < extended.length ∨ slot = nilRef)
    (val : extended.getD slot false = b) :
    Trace nilRef (refs ++ [slot]) (orig ++ [b]) extended := by
  refine ⟨by simp [h.1], ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (h.2.1 r hr).imp (fun l => l.trans_le len) id
    · simpa using (List.mem_singleton.mp hr).symm ▸ hs
  · intro i
    rw [snoc_read, snoc_read, h.1]
    by_cases hi : i = orig.length
    · rw [if_pos hi, if_pos hi]
      exact val.symm
    · rw [if_neg hi, if_neg hi, h.2.2]
      rcases traced_ref h i with lt | eq
      · exact (keep _ lt).symm
      · rw [eq, List.getD_eq_default _ _ hn,
          List.getD_eq_default _ _ (len.trans hn)]

private theorem alias_in_range {pin nilRef : ℕ} {refs : List ℕ} {orig reduced : List Bool}
    (h : Trace nilRef refs orig reduced) (g : Gate) :
    aliasRef pin nilRef refs g < reduced.length ∨ aliasRef pin nilRef refs g = nilRef := by
  unfold aliasRef
  split
  · split
    · exact Or.inr rfl
    · exact traced_ref h _
  all_goals exact Or.inr rfl

private theorem alias_correct {pin nilRef : ℕ} {refs : List ℕ} {orig reduced : List Bool}
    (h : Trace nilRef refs orig reduced) (hn : reduced.length ≤ nilRef)
    (fixed : orig.getD pin false = false) {g : Gate}
    (fan : g.inputs.length ≤ 2) (skip : zeroReader pin g = true) :
    reduced.getD (aliasRef pin nilRef refs g) false = gateValue orig g := by
  have falseValue := List.getD_eq_default reduced false hn
  have lookup i := (h.2.2 i).symm
  obtain ⟨op, inputs⟩ := g
  cases op
  · have pin_mem : pin ∈ inputs := by simpa [zeroReader] using skip
    have hf : false ∈ inputs.map (fun i => orig.getD i false) :=
      List.mem_map.mpr ⟨pin, pin_mem, fixed⟩
    change reduced.getD nilRef false = (inputs.map (fun i => orig.getD i false)).all id
    rw [falseValue]
    cases hall : (inputs.map (fun i => orig.getD i false)).all id
    · rfl
    · exact (Bool.false_ne_true ((List.all_eq_true.mp hall) _ hf)).elim
  · cases inputs with
    | nil => simp [zeroReader] at skip
    | cons a rest =>
      cases rest with
      | nil =>
        have ha : a = pin := by simpa [zeroReader, eq_comm] using skip
        subst a
        have ref : aliasRef pin nilRef refs ⟨.or,[pin]⟩ = nilRef := by simp [aliasRef]
        rw [ref]
        change reduced.getD nilRef false = (orig.getD pin false || false)
        rw [falseValue, fixed]
        rfl
      | cons b rest =>
        have hr : rest = [] := by
          change (a :: b :: rest).length ≤ 2 at fan
          simp only [List.length_cons] at fan
          exact List.length_eq_zero_iff.mp (by omega)
        subst rest
        by_cases ha : a = pin
        · subst a
          by_cases hb : b = pin
          · subst b
            have ref : aliasRef pin nilRef refs ⟨.or,[pin,pin]⟩ = nilRef := by simp [aliasRef]
            rw [ref]
            change reduced.getD nilRef false =
              (orig.getD pin false || (orig.getD pin false || false))
            rw [falseValue, fixed]
            rfl
          · have e : aliasRef pin nilRef refs ⟨.or,[pin,b]⟩ = refs.getD b nilRef := by
              simp [aliasRef, hb]
            rw [e, lookup]
            change orig.getD b false = (orig.getD pin false || (orig.getD b false || false))
            rw [fixed, Bool.false_or, Bool.or_false]
        · have hm : pin ∈ [a,b] := by simpa [zeroReader] using skip
          have hb : b = pin := by
            rcases List.mem_cons.mp hm with equal | last
            · exact (ha equal.symm).elim
            · exact (List.mem_singleton.mp last).symm
          subst b
          have e : aliasRef pin nilRef refs ⟨.or,[a,pin]⟩ = refs.getD a nilRef := by
            simp [aliasRef, ha]
          rw [e, lookup]
          change orig.getD a false = (orig.getD a false || (orig.getD pin false || false))
          rw [fixed, Bool.or_false, Bool.or_false]
  all_goals simp [zeroReader] at skip

private theorem rewire_correct {nilRef : ℕ} {refs : List ℕ} {orig reduced : List Bool}
    (h : Trace nilRef refs orig reduced) (g : Gate) :
    gateValue reduced (rewire nilRef refs g) = gateValue orig g := by
  unfold gateValue rewire
  simp only [List.map_map, Function.comp_def, ← h.2.2]

set_option maxHeartbeats 1000000 in
private theorem restricted_eval (gs : List Gate) {pin nilRef : ℕ}
    (refs : List ℕ) (orig reduced : List Bool)
    (h : Trace nilRef refs orig reduced) (fixed : orig.getD pin false = false)
    (pinIn : pin < orig.length) (bound : reduced.length + gs.length ≤ nilRef)
    (fan : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    Trace nilRef (restrictGates pin nilRef reduced.length refs gs).2 (evalGates gs orig)
      (evalGates (restrictGates pin nilRef reduced.length refs gs).1 reduced) := by
  induction gs generalizing refs orig reduced with
  | nil => exact h
  | cons g gs ih =>
    have ft : ∀ t ∈ gs, t.inputs.length ≤ 2 := fun t ht => fan t (List.mem_cons_of_mem _ ht)
    have fp : (orig ++ [gateValue orig g]).getD pin false = false := by
      rw [List.getD_append _ _ _ _ pinIn, fixed]
    have pinIn' : pin < (orig ++ [gateValue orig g]).length := by simp; omega
    by_cases skip : zeroReader pin g = true
    · have val := alias_correct h (by simp at bound; omega) fixed (fan g List.mem_cons_self) skip
      have trace' := extend_trace h (le_refl reduced.length)
        (by simp at bound; omega) (fun _ _ => rfl) (alias_in_range h g) val
      simpa only [restrictGates, skip, if_true, evalGates, List.foldl_cons] using
        ih (refs ++ [aliasRef pin nilRef refs g]) (orig ++ [gateValue orig g]) reduced
          trace' fp pinIn' (by simp at bound; omega) ft
    · let val := gateValue reduced (rewire nilRef refs g)
      have val_eq : val = gateValue orig g := rewire_correct h g
      have grow : (reduced ++ [val]).length = reduced.length+1 := by simp
      have tr : Trace nilRef (refs ++ [reduced.length]) (orig ++ [gateValue orig g])
          (reduced ++ [val]) := by
        apply extend_trace h (by rw [grow]; omega) (by rw [grow]; simp at bound; omega)
          (fun i hi => List.getD_append _ _ _ _ hi) (Or.inl (by rw [grow]; omega))
        rw [snoc_read, if_pos rfl, val_eq]
      have rest := ih (refs ++ [reduced.length]) (orig ++ [gateValue orig g])
        (reduced ++ [val]) tr fp pinIn' (by rw [grow]; simp at bound; omega) ft
      rw [restrictGates, if_neg skip]
      simpa only [evalGates, List.foldl_cons, grow, val] using rest

private theorem skip_is_not_inverter {pin : ℕ} {g : Gate}
    (h : zeroReader pin g = true) : inverter g = false := by
  obtain ⟨op, _⟩ := g
  cases op <;> simp_all [inverter, zeroReader]

private theorem restriction_counts (gs : List Gate) (pin nilRef next : ℕ) (refs : List ℕ) :
    let small := (restrictGates pin nilRef next refs gs).1
    small.length + gs.countP (zeroReader pin) = gs.length ∧
      small.countP inverter = gs.countP inverter := by
  induction gs generalizing next refs with
  | nil => simp [restrictGates]
  | cons g gs ih =>
    by_cases skip : zeroReader pin g = true
    · have hn := skip_is_not_inverter skip
      obtain ⟨hsize, hnots⟩ := ih next (refs ++ [aliasRef pin nilRef refs g])
      simp [restrictGates, skip, hn, hnots]
      omega
    · obtain ⟨hsize, hnots⟩ := ih (next+1) (refs ++ [next])
      have rn : inverter (rewire nilRef refs g) = inverter g := rfl
      constructor
      · simp only [restrictGates, if_neg skip, List.length_cons, List.countP_cons]
        simp [skip]
        omega
      · simp only [restrictGates, if_neg skip, List.countP_cons, rn, hnots]

private theorem restriction_legal (gs : List Gate) (pin nilRef next : ℕ) (refs : List ℕ)
    (legal : FanInTwo ⟨gs,0⟩) :
    FanInTwo ⟨(restrictGates pin nilRef next refs gs).1,0⟩ := by
  induction gs generalizing next refs with
  | nil => simpa [restrictGates] using legal
  | cons g gs ih =>
    have rest : FanInTwo ⟨gs,0⟩ := fun t ht => legal t (List.mem_cons_of_mem _ ht)
    by_cases skip : zeroReader pin g = true
    · simpa [restrictGates, skip] using ih next (refs ++ [aliasRef pin nilRef refs g]) rest
    · intro t ht
      have ht' : t ∈ rewire nilRef refs g :: (restrictGates pin nilRef (next+1) (refs ++ [next]) gs).1 := by
        simpa only [restrictGates, if_neg skip] using ht
      rcases List.mem_cons.mp ht' with rfl | ht
      · obtain ⟨op,cap⟩ := legal g List.mem_cons_self
        exact ⟨op, by simpa [rewire] using cap⟩
      · exact ih (next+1) (refs ++ [next]) rest t ht

private theorem inv_true (g : Gate) : inverter g = true ↔ g.op = .not := by
  obtain ⟨op, ins⟩ := g
  cases op <;> simp [inverter]

private theorem and_or_order (g : Gate) (low high : List Bool)
    (op : g.op = .and ∨ g.op = .or)
    (bound : ∀ i ∈ g.inputs, low.getD i false ≤ high.getD i false) :
    gateValue low g ≤ gateValue high g := by
  apply Bool.le_iff_imp.mpr
  rcases g with ⟨operation, ins⟩
  rcases op with h | h <;> change operation = _ at h <;> subst operation
  · intro yes
    apply List.all_eq_true.mpr
    intro b member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    apply (Bool.le_iff_imp.mp (bound i hi))
    exact List.all_eq_true.mp yes _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  · intro yes
    obtain ⟨b, member, hb⟩ := List.any_eq_true.mp yes
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨i,hi,rfl⟩,
      (Bool.le_iff_imp.mp (bound i hi)) hb⟩

private theorem inverter_order (g : Gate) (low high : List Bool) (isNot : g.op = .not)
    (bound : ∀ i, low.getD i false ≤ high.getD i false) :
    gateValue high g ≤ gateValue low g := by
  obtain ⟨op, ins⟩ := g
  change op = .not at isNot
  subst op
  cases ins with
  | nil => rfl
  | cons i rest =>
    change Bool.not (high.getD i false) ≤ Bool.not (low.getD i false)
    have flips : ∀ a b : Bool, a ≤ b → Bool.not b ≤ Bool.not a := by decide
    exact flips _ _ (bound i)

private def ReadOrder (usable : ℕ → Prop) (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, usable i → a.getD i false ≤ b.getD i false

private theorem append_order {usable : ℕ → Prop} {a b : List Bool} {x y : Bool}
    (h : ReadOrder usable a b) (step : x ≤ y) :
    ReadOrder usable (a ++ [x]) (b ++ [y]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i hi
  rw [snoc_read, snoc_read, h.1]
  split
  · exact step
  · exact h.2 i hi

private theorem only_and_or {gs : List Gate}
    (basis : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (no : gs.countP inverter = 0) :
    ∀ g ∈ gs, g.op = .and ∨ g.op = .or := by
  intro g hg
  rcases basis g hg with op | op | op
  · exact Or.inl op
  · exact Or.inr op
  · have positive := List.countP_pos_iff.mpr ⟨g,hg,(inv_true g).mpr op⟩
    omega

private theorem fold_order (gs : List Gate) (usable : ℕ → Prop) (low high : List Bool)
    (basis : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (reads : ∀ g ∈ gs, ∀ i ∈ g.inputs, usable i) (start : ReadOrder usable low high) :
    ReadOrder usable (evalGates gs low) (evalGates gs high) := by
  induction gs generalizing low high with
  | nil => exact start
  | cons g gs ih =>
    have val := and_or_order g low high (basis g List.mem_cons_self)
      (fun i hi => start.2 i (reads g List.mem_cons_self i hi))
    exact ih (low ++ [gateValue low g]) (high ++ [gateValue high g])
      (fun t ht => basis t (List.mem_cons_of_mem _ ht))
      (fun t ht => reads t (List.mem_cons_of_mem _ ht))
      (append_order start val)

private theorem fold_preserves_input (gs : List Gate) (inputs : List Bool) {i : ℕ}
    (hi : i < inputs.length) :
    (evalGates gs inputs).getD i false = inputs.getD i false := by
  induction gs generalizing inputs with
  | nil => rfl
  | cons g gs ih =>
    change (evalGates gs (inputs ++ [gateValue inputs g])).getD i false = _
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hi]

private theorem no_reader_order (gs : List Gate) (pin : ℕ) (low high : List Bool)
    (basis : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (one : gs.countP inverter = 1)
    (none : ∀ g ∈ gs, zeroReader pin g = false)
    (forward : ReadOrder (fun _ => True) low high)
    (reverse : ReadOrder (· ≠ pin) high low) :
    ReadOrder (· ≠ pin) (evalGates gs high) (evalGates gs low) := by
  have pos : 0 < gs.countP inverter := by omega
  obtain ⟨inv, member, isInv⟩ := List.countP_pos_iff.mp pos
  obtain ⟨beginning, last, rfl⟩ := List.append_of_mem member
  have bl : ∀ g ∈ beginning, g.op = .and ∨ g.op = .or ∨ g.op = .not :=
    fun g hg => basis g (List.mem_append_left _ hg)
  have br : ∀ g ∈ last, g.op = .and ∨ g.op = .or ∨ g.op = .not :=
    fun g hg => basis g (List.mem_append_right _ (List.mem_cons_of_mem _ hg))
  have counts : beginning.countP inverter = 0 ∧ last.countP inverter = 0 := by
    rw [List.countP_append, List.countP_cons] at one
    simp only [isInv, if_true] at one
    omega
  have goodL := only_and_or bl counts.1
  have goodR := only_and_or br counts.2
  have forbids (g : Gate) (mem : g ∈ beginning ++ inv :: last)
      (ao : g.op = .and ∨ g.op = .or) (i : ℕ) (hi : i ∈ g.inputs) : i ≠ pin := by
    intro eq
    subst i
    have seen := none g mem
    rcases g with ⟨op, ins⟩
    rcases ao with equal | equal <;> change op = _ at equal <;> subst op <;>
      simp_all [zeroReader]
  have lohi := fold_order beginning (fun _ => True) low high goodL (fun _ _ _ _ => trivial) forward
  have hilo := fold_order beginning (· ≠ pin) high low goodL
    (fun g mem i hi => forbids g (List.mem_append_left _ mem) (goodL g mem) i hi) reverse
  have neg := inverter_order inv (evalGates beginning low) (evalGates beginning high)
    ((inv_true inv).mp isInv) (fun i => lohi.2 i trivial)
  have core := fold_order last (· ≠ pin) _ _ goodR
    (fun g mem i hi => forbids g (List.mem_append_right _ (List.mem_cons_of_mem _ mem)) (goodR g mem) i hi)
    (append_order hilo neg)
  simpa only [evalGates, List.foldl_append, List.foldl_cons] using core

def pad {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (x : Fin m → Bool) (i : Fin n) : Bool :=
  if i = pin then false else x (v i)

private def initialRefs {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (nilRef : Nat) : List Nat :=
  List.ofFn fun i => if i = pin then nilRef else (v i).val

private theorem readFn {n : Nat} {α : Type*} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

private theorem initial_trace {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (nilRef : Nat)
    (hn : m ≤ nilRef) (x : Fin m → Bool) :
    Trace nilRef (initialRefs pin v nilRef) (List.ofFn (pad pin v x)) (List.ofFn x) := by
  refine ⟨by simp [initialRefs], ?_, ?_⟩
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    split <;> first | exact Or.inr rfl | exact Or.inl (by simpa using (v i).isLt)
  · intro j
    by_cases hj : j < n
    · let i : Fin n := ⟨j,hj⟩
      change (List.ofFn (pad pin v x)).getD i.val false = (List.ofFn x).getD ((initialRefs pin v nilRef).getD i.val nilRef) false
      rw [readFn,initialRefs,readFn]
      by_cases hi : i = pin
      · simp only [pad,hi,if_pos]
        rw [List.getD_eq_default _ _ (by simpa using hn)]
      · simp only [pad,hi,if_false,readFn]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default (initialRefs pin v nilRef) _ (by simp [initialRefs]; omega), List.getD_eq_default _ _ (by simpa using hn)]

def restrictTo {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) : Circuit :=
  let missing := m + C.gates.length
  let result := restrictGates pin.val missing m (initialRefs pin v missing) C.gates
  ⟨result.1,result.2.getD C.output missing⟩

theorem eval {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) (legal : FanInTwo C)
    (x : Fin m → Bool) : (restrictTo pin v C).eval (List.ofFn x) = C.eval (List.ofFn (pad pin v x)) := by
  have fixed : (List.ofFn (pad pin v x)).getD pin.val false = false := by rw [readFn]; simp [pad]
  have result := restricted_eval C.gates (initialRefs pin v (m+C.gates.length))
    (List.ofFn (pad pin v x)) (List.ofFn x) (initial_trace pin v _ (by omega) x) fixed
    (by simpa using pin.isLt) (by simp) (fun g hg => (legal g hg).2)
  simpa only [List.length_ofFn, restrictTo, Circuit.eval, Circuit.wires, evalGates, gateValue] using (result.2.2 C.output).symm

theorem fan {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) (legal : FanInTwo C) :
    FanInTwo (restrictTo pin v C) :=
  restriction_legal C.gates pin.val (m+C.gates.length) m (initialRefs pin v (m+C.gates.length)) legal

theorem notCount {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) :
    (restrictTo pin v C).gates.countP inverter = C.gates.countP inverter :=
  (restriction_counts C.gates pin.val (m+C.gates.length) m (initialRefs pin v (m+C.gates.length))).2

private theorem inputOrder {n : Nat} (a b : Fin n → Bool) (p : Nat → Prop)
    (hab : ∀ i : Fin n, p i.val → a i ≤ b i) : ReadOrder p (List.ofFn a) (List.ofFn b) := by
  refine ⟨by simp,?_⟩
  intro i hi
  by_cases h : i < n
  · exact (readFn a ⟨i,h⟩ false).symm ▸ (readFn b ⟨i,h⟩ false).symm ▸ hab ⟨i,h⟩ hi
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem smaller {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) (legal : FanInTwo C)
    (one : C.gates.countP inverter ≤ 1) (lo hi apart : Fin n → Bool)
    (up : ∀ i, lo i ≤ hi i) (same : ∀ i, i ≠ pin → lo i = hi i)
    (rises : ¬ C.eval (List.ofFn hi) ≤ C.eval (List.ofFn lo))
    (other : C.eval (List.ofFn apart) ≠ apart pin) :
    (restrictTo pin v C).gates.length < C.gates.length := by
  have ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (legal g hg).1
  have count := (restriction_counts C.gates pin.val (m+C.gates.length) m (initialRefs pin v (m+C.gates.length))).1
  change (restrictTo pin v C).gates.length + C.gates.countP (zeroReader pin.val) = C.gates.length at count
  by_contra! bad
  have zero : C.gates.countP (zeroReader pin.val) = 0 := by omega
  have none : ∀ g ∈ C.gates, zeroReader pin.val g = false := by
    intro g hg
    apply Bool.eq_false_iff.mpr
    exact (List.countP_eq_zero.mp zero) _ hg
  have rev := inputOrder hi lo (fun i => i ≠ pin.val) (fun i h => by rw [same i (fun e => h (congrArg Fin.val e))])
  have ordered : ReadOrder (· ≠ pin.val) (evalGates C.gates (List.ofFn hi)) (evalGates C.gates (List.ofFn lo)) := by
    by_cases h : C.gates.countP inverter = 0
    · apply fold_order _ _ _ _ (only_and_or ops h) _ rev
      intro g hg i hi'
      intro eq
      subst i
      have ng := none g hg
      obtain ha | ha := only_and_or ops h g hg <;> cases g with | mk op ins =>
        change op = _ at ha; subst op; simp_all [zeroReader]
    · exact no_reader_order C.gates pin.val _ _ ops (by omega) none (inputOrder lo hi _ (fun i _ => up i)) rev
  have out : C.output ≠ pin.val := by
    intro eq
    apply other
    change (evalGates C.gates (List.ofFn apart)).getD C.output false = _
    rw [eq,fold_preserves_input _ _ (by simpa using pin.isLt),readFn]
  exact rises (ordered.2 C.output out)

def UniqueNot (gs : List Gate) := ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j

theorem countOfUnique (gs : List Gate) (huniq : UniqueNot gs) : gs.countP inverter ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.countP_cons]
    by_cases hg : g.op = GateOp.not
    · have hrest : gs.countP inverter = 0 := by
        rw [List.countP_eq_zero]
        intro t ht
        obtain ⟨idx,rfl⟩ := List.mem_iff_get.1 ht
        intro ht
        have eq := huniq ⟨0,by simp⟩ ⟨idx.val+1,by simp [idx.isLt]⟩ hg ((inv_true _).1 ht)
        simp at eq
      simp [(inv_true g).2 hg,hrest]
    · have hle := ih (fun i j hi hj => by
        have eq := huniq ⟨i.val+1,by simp [i.isLt]⟩ ⟨j.val+1,by simp [j.isLt]⟩ hi hj
        exact Fin.ext (by simpa using congrArg Fin.val eq))
      have hgnf : inverter g = false := Bool.eq_false_iff.2 (fun hh => hg ((inv_true g).1 hh))
      simp [hgnf,hle]

theorem uniqueOfCount (gs : List Gate) (hc : gs.countP inverter ≤ 1) : UniqueNot gs := by
  induction gs with
  | nil => intro i; exact Fin.elim0 i
  | cons g gs ih =>
    intro i j
    rw [List.countP_cons] at hc
    have rest : gs.countP inverter ≤ 1 := by split at hc <;> omega
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · intros; rfl
    · intro hg hb
      have h := (inv_true g).2 hg
      have ht : 0 < gs.countP inverter := List.countP_pos_iff.mpr ⟨gs.get b,List.get_mem _ _,(inv_true _).2 hb⟩
      rw [if_pos h] at hc; omega
    · intro ha hg
      have h := (inv_true g).2 hg
      have ht : 0 < gs.countP inverter := List.countP_pos_iff.mpr ⟨gs.get a,List.get_mem _ _,(inv_true _).2 ha⟩
      rw [if_pos h] at hc; omega
    · intro ha hb
      exact congrArg Fin.succ (ih rest a b ha hb)

theorem unique {n m : Nat} (pin : Fin n) (v : Fin n → Fin m) (C : Circuit) (hc : UniqueNot C.gates) :
    UniqueNot (restrictTo pin v C).gates := uniqueOfCount _ (by rw [notCount]; exact countOfUnique _ hc)

end PEqualNP.Outside.L_meta_119019.TwinRestriction

namespace PEqualNP.Outside.L_meta_119019.TwinExpansion

open PEqualNP.CircuitLowerBounds

def wire {m n : Nat} (v : Fin m → Fin (n + 1)) (i : Nat) : Nat :=
  if h : i < m then (v ⟨i, h⟩).val else n + 1 + (i - m)

def rewire {m n : Nat} (v : Fin m → Fin (n + 1)) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wire v)⟩

def mergedInputs {n : Nat} (a b : Fin n) (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ [x a || x b]

def values {m n : Nat} (v : Fin m → Fin (n + 1)) (p : List Bool) (i : Fin m) : Bool :=
  p.getD (v i).val false

def expand {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (C : Circuit) : Circuit :=
  ⟨⟨.or, [a.val,b.val]⟩ :: C.gates.map (rewire v), wire v C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read {m n : Nat} (v : Fin m → Fin (n + 1)) (p suffix : List Bool)
    (hp : p.length = n + 1) (i : Nat) :
    (p ++ suffix).getD (wire v i) false = (List.ofFn (values v p) ++ suffix).getD i false := by
  by_cases h : i < m
  · simp only [wire, dite_eq_left h]
    rw [List.getD_append _ _ _ _ (by rw [hp]; exact (v ⟨i,h⟩).isLt)]
    rw [List.getD_append _ _ _ _ (by simpa using h)]
    rw [List.getD_eq_getElem (List.ofFn (values v p)) false (by simpa using h)]
    simp [values]
  · simp only [wire, dite_eq_right h]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp [hp]

theorem folds {m n : Nat} (v : Fin m → Fin (n + 1)) (p : List Bool) (hp : p.length = n + 1)
    (gates : List Gate) (suffix : List Bool) (i : Nat) :
    ((gates.map (rewire v)).foldl step (p ++ suffix)).getD (wire v i) false =
    (gates.foldl step (List.ofFn (values v p) ++ suffix)).getD i false := by
  induction gates generalizing suffix with
  | nil => exact read v p suffix hp i
  | cons g gs ih =>
    have hg : ((rewire v g).inputs.map fun j => (p ++ suffix).getD j false) =
        g.inputs.map (fun j => (List.ofFn (values v p) ++ suffix).getD j false) := by
      simp only [rewire, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro j _
      exact read v p suffix hp j
    simp only [List.map_cons, List.foldl_cons, step]
    rw [hg]
    change ((gs.map (rewire v)).foldl step ((p ++ suffix) ++ _)).getD _ _ = _
    rw [List.append_assoc, List.append_assoc]
    exact ih _

theorem valuesMerged {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (x : Fin n → Bool) (i : Fin m) :
    values v (mergedInputs a b x) i = if h : (v i).val < n then x ⟨(v i).val,h⟩ else x a || x b := by
  unfold values mergedInputs
  by_cases h : (v i).val < n
  · rw [dite_eq_left h, List.getD_append _ _ _ _ (by simpa using h)]
    rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [dite_eq_right h, List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    have e : (v i).val = n := by have := (v i).isLt; omega
    simp [e]
theorem eval {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (C : Circuit)
    (x : Fin n → Bool) :
    (expand a b v C).eval (List.ofFn x) = C.eval (List.ofFn (values v (mergedInputs a b x))) := by
  have initial : step (List.ofFn x) ⟨.or,[a.val,b.val]⟩ = mergedInputs a b x := by
    simp [step, mergedInputs, GateOp.eval]
  have hp : (mergedInputs a b x).length = n + 1 := by simp [mergedInputs]
  have sim := folds v _ hp C.gates [] C.output
  simp only [List.append_nil] at sim
  change ((⟨GateOp.or,[a.val,b.val]⟩ :: C.gates.map (rewire v)).foldl step (List.ofFn x)).getD _ _ = _
  rw [List.foldl_cons, initial]
  exact sim

theorem size {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (C : Circuit) :
    (expand a b v C).gates.length = C.gates.length + 1 := by simp [expand]

theorem monotone {m n : Nat} (a b : Fin n) (v : Fin m → Fin (n + 1)) (C : Circuit)
    (legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ (expand a b v C).gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hm
  · simp
  · obtain ⟨old, h, rfl⟩ := List.mem_map.mp hm
    simpa [rewire] using legal old h

def lastPair : Fin 7 → Fin 9 := ![0,1,2,3,4,5,8]

theorem lastValues (x : Fin 8 → Bool) :
    values lastPair (mergedInputs 6 7 x) = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6 || x 7] := by
  funext i
  fin_cases i <;> rfl

theorem evalLast (C : Circuit) (x : Fin 8 → Bool) :
    (expand 6 7 lastPair C).eval (List.ofFn x) = C.eval (List.ofFn ![x 0,x 1,x 2,x 3,x 4,x 5,x 6 || x 7]) := by
  rw [eval, lastValues]

end PEqualNP.Outside.L_meta_119019.TwinExpansion

namespace PEqualNP.Outside.L_meta_119019.TwinTransfer

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Replacement {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ C : Circuit, FanInTwo C → TwinRestriction.UniqueNot C.gates →
    (∀ x, C.eval (List.ofFn x) = f x) →
    ∃ D : Circuit, (∀ g ∈ D.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      D.gates.length ≤ C.gates.length ∧ ∀ x, D.eval (List.ofFn x) = f x

end PEqualNP.Outside.L_meta_119019.TwinTransfer

namespace PEqualNP.Outside.L_meta_119019.Transfer

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TwinTransfer

theorem labeled {n m : Nat} (F : (Fin n → Bool) → Bool) (f : (Fin m → Bool) → Bool)
    (pin mate : Fin n) (project : Fin n → Fin m) (lift : Fin m → Fin (n+1))
    (quotient : Replacement f) (pinZero : ∀ y, F (TwinRestriction.pad pin project y) = f y)
    (split : ∀ x, f (TwinExpansion.values lift (TwinExpansion.mergedInputs mate pin x)) = F x)
    (lo hi apart : Fin n → Bool) (up : ∀ i, lo i ≤ hi i)
    (otherInputs : ∀ i, i ≠ pin → lo i = hi i)
    (rises : ¬ F hi ≤ F lo) (apartOutput : F apart ≠ apart pin) : Replacement F := by
  intro C legal uniq computes
  let reduced := TwinRestriction.restrictTo pin project C
  have reducedCorrect (y : Fin m → Bool) : reduced.eval (List.ofFn y) = f y :=
    (TwinRestriction.eval pin project C legal y).trans ((computes _).trans (pinZero y))
  obtain ⟨D,monotone,cost,correct⟩ := quotient reduced (TwinRestriction.fan pin project C legal)
    (TwinRestriction.unique pin project C uniq) reducedCorrect
  have saves := TwinRestriction.smaller pin project C legal (TwinRestriction.countOfUnique _ uniq)
    lo hi apart up otherInputs (by simpa only [computes] using rises)
    (by simpa only [computes] using apartOutput)
  refine ⟨TwinExpansion.expand mate pin lift D, TwinExpansion.monotone _ _ _ D monotone, ?_, ?_⟩
  · rw [TwinExpansion.size]
    change reduced.gates.length < C.gates.length at saves
    omega
  · intro x
    exact (TwinExpansion.eval mate pin lift D x).trans ((correct _).trans (split x))

def listed {n : Nat} (es : List Nat) (x : Fin n → Bool) : Bool := decide
  (∃ i < es.length / 2, (List.ofFn x).getD (es.getD (2*i) 0) false = true ∧
    (List.ofFn x).getD (es.getD (2*i+1) 0) false = true)

def seven : List Nat := [0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6, 3, 6, 4, 6, 5, 6]
def eight : List Nat := [0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7]
def project : Fin 8 → Fin 7 := ![0, 2, 3, 1, 6, 6, 4, 5]
def lift : Fin 7 → Fin 9 := ![0, 3, 1, 2, 6, 7, 8]
def lo : Fin 8 → Bool := fun i => decide (i = 0)
def hi : Fin 8 → Bool := fun i => decide (i = 0 ∨ i = 5)
def apart : Fin 8 → Bool := fun i => decide (i = 0 ∨ i = 4)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem fixedZero : ∀ y, listed eight (TwinRestriction.pad 5 project y) = listed seven y := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem merged : ∀ x : Fin 8 → Bool, listed seven (TwinExpansion.values lift (TwinExpansion.mergedInputs 4 5 x)) =
    listed eight x := by decide +kernel

theorem oldGraph : Replacement (n:=7) (listed seven) := by
  intro C legal uniq computes
  obtain ⟨gs,o,fit,size,spec⟩ := PEqualNP.Outside.L_meta_119019.Minor.predecessor C.gates C.output
    (fun g hg => ⟨(legal g hg).1,(legal g hg).2⟩) uniq computes
  exact ⟨⟨gs,o⟩,fit,size,spec⟩

theorem noSaving : Replacement (n:=8) (listed eight) :=
  labeled (listed eight) (listed seven) 5 4 project lift oldGraph fixedZero merged lo hi apart
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_119019.Transfer

open PEqualNP.Outside.L_meta_119019.Transfer in
theorem PEqualNP.Outside.L_meta_119019 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 4, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o fit uniq spec
  obtain ⟨D,valid,size,correct⟩ := noSaving ⟨gs,o⟩
    (fun g hg => ⟨(fit g hg).1,(fit g hg).2⟩) uniq spec
  exact ⟨D.gates,D.output,valid,size,correct⟩

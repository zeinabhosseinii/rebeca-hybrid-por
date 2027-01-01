import JournalLocalEvidence
import ScalarCppText

namespace CastReceiverFault
open AriaScalarCppText AriaProjection AriaLocalEvidence

-- Check the actual emitted lambda in both builds, including its argument
-- and destination. In particular a hoisted division would fail this test.
def signature := ["(", "[", "&", "]", "(", ")", "{", "auto", "__aria_send_receiver", "="]
def expected := (lex r#"([&]() {
  auto __aria_send_receiver = (temp0=(dynamic_cast<ReceiverActor*>(_ref_sender)),
    assertion(temp0!= null, "Null Pointer Exception in method " + reactiveClassName + "." + methodName + "line 5"), temp0);
  auto __aria_send_arg_0 = ariaCheckedInt({1, _ref_divisor}, AriaIntOp::divide);
  auto __aria_send_after = _ref_now;
  auto __aria_send_deadline = MAX_TIME;
  return __aria_send_receiver->_timed_msg_reply(myID, __aria_send_arg_0, __aria_send_after, __aria_send_deadline);
}());"#).get (by native_decide)
def fullCpp := include_str "full/ReceiverActor.cpp"
def onlineCpp := include_str "online/ReceiverActor.cpp"
theorem order : matchesTokens fullCpp signature expected = true ∧
    matchesTokens onlineCpp signature expected = true := by native_decide
def full_segment := checked_tokens_segment order.1
def online_segment := checked_tokens_segment order.2

def methods : Methods :=
  ⟨include_str "projectSyntax.jvm", include_str "projectType.jvm",
   include_str "syntaxList.jvm", include_str "node.jvm"⟩
def ast := include_str "Model.json"
def full := include_str "full.scoped"
def online := include_str "online.scoped"
def alter (log : String) := log.replace "fault assertion" "fault zeroDivisor"

-- Even jointly tampered reports must not certify an argument-first fault.
theorem rejects_argument_first :
    (certify methods ast (alter full) (alter online) (fun _ => 0)).isSome = false := by
  native_decide
end CastReceiverFault

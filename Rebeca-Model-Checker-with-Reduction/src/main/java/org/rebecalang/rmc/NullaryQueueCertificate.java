package org.rebecalang.rmc;

import java.util.*;
import com.google.gson.*;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.*;
import org.rebecalang.compiler.propertycompiler.generalrebeca.objectmodel.PropertyModel;

/** Sufficient zero-time queue-bag certificate for primitive payloads. Never used without runtime avoidance closure and proviso. */
public final class NullaryQueueCertificate {
 public static final class Result {
  public final List<List<List<List<Boolean>>>> sends=new ArrayList<>(), conflicts=new ArrayList<>();
  public final List<List<Boolean>> known=new ArrayList<>(), variablePayload=new ArrayList<>();
  public long tokenBound;
  private Set<Integer> reachableActions;
  public int commutingScalarPairs;
 }
 private static Object scalarExpression(Expression e){
  if(e instanceof Literal literal)return List.of("literal",e.getType().getTypeName(),literal.getLiteralValue());
  if(e instanceof TermPrimary term)return List.of("field",term.getName());
  if(e instanceof BinaryExpression binary)return List.of("binary",binary.getOperator(),scalarExpression(binary.getLeft()),scalarExpression(binary.getRight()));
  if(e instanceof UnaryExpression unary)return List.of("unary",unary.getOperator(),scalarExpression(unary.getExpression()));
  throw new PropertyObservationMetadata.Reject("opaque scalar fingerprint");
 }
 private static Object scalarProgram(Statement s){
  if(s instanceof BlockStatement block){List<Object> program=new ArrayList<>();for(var child:block.getStatements()){var node=scalarProgram(child);if(node!=null)program.add(node);}return program;}
  if(s instanceof DotPrimary)return null; // Sends are separate queue-vector additions, proved nonthrowing by the token bound.
  if(s instanceof BinaryExpression assignment)return List.of("assign",PropertyObservationMetadata.term(assignment.getLeft()).getName(),scalarExpression(assignment.getRight()));
  if(s instanceof ConditionalStatement branch)return Arrays.asList("if",scalarExpression(branch.getCondition()),scalarProgram(branch.getStatement()),branch.getElseStatement()==null?null:scalarProgram(branch.getElseStatement()));
  if(s instanceof TermPrimary)return "assertion_present"; // Such methods are explicitly excluded from scalar-equivalence relaxation.
  throw new PropertyObservationMetadata.Reject("opaque scalar program");
 }
 private static List<List<String>> sends(Statement statement,PropertyObservationMetadata.Effects context,boolean inBranch,boolean allowConditional,Map<List<String>,List<Object>> literals,Set<List<String>> variablePayloads){
  List<List<String>> out=new ArrayList<>();
  if(statement instanceof BlockStatement block){for(var child:block.getStatements())out.addAll(sends(child,context,inBranch,allowConditional,literals,variablePayloads));}
  else if(statement instanceof ConditionalStatement branch){out.addAll(sends(branch.getStatement(),context,true,allowConditional,literals,variablePayloads));if(branch.getElseStatement()!=null)out.addAll(sends(branch.getElseStatement(),context,true,allowConditional,literals,variablePayloads));}
  else if(statement instanceof DotPrimary dot){
   PropertyObservationMetadata.need(allowConditional||!inBranch,"conditional runtime send");
   var receiver=PropertyObservationMetadata.term(dot.getLeft());var call=(TermPrimary)dot.getRight();
   String target="self".equals(receiver.getName())?context.instance:context.index.bindings.get(context.instance).get(receiver.getName());
   PropertyObservationMetadata.need(target!=null,"unresolved send");List<String> label=List.of(target,call.getName().toUpperCase(Locale.ROOT));
   var arguments=call.getParentSuffixPrimary().getArguments();
   // Effects.walk has already checked purity and recorded reads of all send arguments.
   if(arguments.stream().allMatch(arg->arg instanceof Literal)){
    List<Object> payload=new ArrayList<>();
    for(var arg:arguments)payload.add(scalarExpression(arg));
    var previous=literals.putIfAbsent(label,payload);
    if(previous!=null&&!previous.equals(payload))variablePayloads.add(label);
   }else{
    variablePayloads.add(label);
   }
   out.add(label);
  }
  return out;
 }
 public record Assessment(Result certificate,String reason) {}
 public static Result analyze(RebecaModel model,PropertyModel property,int width){return assess(model,property,width).certificate();}
 public static Assessment assess(RebecaModel model,PropertyModel property,int width){
  try{
   PropertyObservationMetadata.need(property!=null,"external property required");
   return new Assessment(analyzeChecked(model,property,width),null);
  }
  catch(RuntimeException failure){return new Assessment(null,failure.getMessage()==null?failure.getClass().getSimpleName():failure.getMessage());}
 }
 /** Reachable action superset from constructor seeds, when queue capacity is proved. */
 static Set<Integer> capacityCheckedActions(RebecaModel model,int width){
  try{
   return analyzeChecked(model,null,width).reachableActions;
  }catch(PropertyObservationMetadata.Reject failure){
   return null;
  }
 }
 /**
  * A receiver and all of its transitive senders form a closed region. If constructors
  * seed at most one frame there and each handler in the region can add at most one,
  * an enabled receiver owns the only frame in the region. Reserve an extra slot
  * for the enqueue before dequeue. Count both branches of a conditional.
  */
 static Set<String> singleFrameRegions(RebecaModel model) {
  try {
   PropertyObservationMetadata.need(!PropertyObservationMetadata.hasModelAnnotations(model), "annotated model");
   var index = new PropertyObservationMetadata.Index(model);
   Map<String, Set<String>> incoming = new HashMap<>();
   Map<String, List<List<String>>> handlerTargets = new HashMap<>();
   List<String> seeds = new ArrayList<>();
   Map<List<String>, List<Object>> literals = new HashMap<>();
   Set<List<String>> variablePayloads = new HashSet<>();
   for (String actor : index.instances.keySet()) incoming.put(actor, new HashSet<>());
   for (var entry : index.instances.entrySet()) {
    String actor = entry.getKey();
    var declaration = entry.getValue();
    List<List<String>> outgoing = new ArrayList<>();
    handlerTargets.put(actor, outgoing);
    for (var method : declaration.getMsgsrvs()) {
     var effects = new PropertyObservationMetadata.Effects(index, actor, method, true);
     effects.walk(method.getBlock(), 0);
     List<String> targets = sends(method.getBlock(), effects, false, true, literals, variablePayloads)
         .stream().map(target -> target.get(0)).toList();
     outgoing.add(targets);
     for (String target : targets) incoming.get(target).add(actor);
    }
    for (var ctor : declaration.getConstructors()) {
     var effects = new PropertyObservationMetadata.Effects(index, actor, ctor, true);
     effects.walk(ctor.getBlock(), 0);
     for (var target : sends(ctor.getBlock(), effects, false, true, literals, variablePayloads))
      seeds.add(target.get(0));
    }
   }
   Set<String> safe = new HashSet<>();
   for (String receiver : index.instances.keySet()) {
    Integer capacity = index.instances.get(receiver).getQueueSize();
    if (capacity == null || capacity <= 2) continue;
    Set<String> region = new HashSet<>();
    Deque<String> pending = new ArrayDeque<>();
    pending.add(receiver);
    while (!pending.isEmpty()) {
     String actor = pending.removeFirst();
     if (region.add(actor)) pending.addAll(incoming.get(actor));
    }
    if (seeds.stream().filter(region::contains).limit(2).count() > 1) continue;
    boolean singleFrame = region.stream().flatMap(actor -> handlerTargets.get(actor).stream())
        .noneMatch(targets -> targets.stream().filter(region::contains).limit(2).count() > 1);
    if (singleFrame) safe.add(receiver);
   }
   return safe;
  } catch (PropertyObservationMetadata.Reject failure) {
   return Set.of();
  }
 }
 /**
  * A false guard in this fragment consumes the only frame in a closed region
  * without sending, writing, or asserting. Every step outside the region
  * therefore commutes with it. Guards come from the compiler AST, while the
  * validated JSON identifies which actions have a conditional dependency.
  */
 static List<List<Integer>> emptyFalseBranches(RebecaModel model, Set<String> conditionalActions) {
  if (conditionalActions.isEmpty()) return List.of();
  Set<String> closedReceivers = singleFrameRegions(model);
  if (closedReceivers.isEmpty()) return List.of();

  var index = new PropertyObservationMetadata.Index(model);
  List<List<Integer>> rows = new ArrayList<>();
  int actorId = 0;
  for (var entry : index.instances.entrySet()) {
   String actor = entry.getKey();
   int messageId = 0;
   for (var method : entry.getValue().getMsgsrvs()) {
    messageId++;
    if (!closedReceivers.contains(actor) || !conditionalActions.contains(actor + "." + method.getName())) continue;
    ParameterGuard guard = parameterGuard(method);
    if (guard != null) rows.add(List.of(actorId, messageId, guard.mask(), guard.bound()));
   }
   actorId++;
  }
  return rows;
 }

 /** A comparison of the sole int argument, with no executable false branch. */
 record ParameterGuard(int mask, int bound) {}
 private static ParameterGuard parameterGuard(MsgsrvDeclaration method) {
  if (method.getFormalParameters().size() != 1 || method.getBlock() == null) return null;
  var parameter = method.getFormalParameters().get(0);
  var statements = method.getBlock().getStatements();
  if (!"int".equals(parameter.getType().getTypeName()) ||
      statements.size() != 1 || !(statements.get(0) instanceof ConditionalStatement branch) ||
      branch.getElseStatement() != null || !(branch.getCondition() instanceof BinaryExpression condition) ||
      !(condition.getLeft() instanceof TermPrimary term) || !parameter.getName().equals(term.getName()) ||
      term.getParentSuffixPrimary() != null || !term.getIndices().isEmpty() ||
      org.rebecalang.compiler.modelcompiler.corerebeca.CoreRebecaLabelUtility.STATE_VARIABLE.equals(term.getLabel()) ||
      !(condition.getRight() instanceof Literal literal) ||
      !Set.of("int", "short", "byte").contains(literal.getType().getTypeName())) return null;
  // Bit positions represent less than, equal to, and greater than the bound.
  Integer mask = Map.of("<", 1, "<=", 3, "==", 2, "!=", 5, ">=", 6, ">", 4)
      .get(condition.getOperator());
  if (mask == null) return null;
  try {
   int bound = Integer.parseInt(literal.getLiteralValue());
   return Integer.toString(bound).equals(literal.getLiteralValue())
       ? new ParameterGuard(mask, bound) : null;
  } catch (NumberFormatException ignored) {
   return null;
  }
 }

 /**
  * The local SVI proof needs every admitted peer to have a defined execution.
  * The native translator emits signed C++ arithmetic directly, so unbounded
  * addition, subtraction and unary negation have no totality certificate here.
  */
 private static final class TotalLocalEffects extends PropertyObservationMetadata.Effects {
  TotalLocalEffects(PropertyObservationMetadata.Index index, String instance, MsgsrvDeclaration method) {
   super(index, instance, method);
  }

  @Override
  void expr(Expression expression, int depth) {
   if (expression instanceof BinaryExpression binary &&
       Set.of("+", "-").contains(binary.getOperator()))
    throw new PropertyObservationMetadata.Reject("unchecked signed arithmetic in local SVI");
   if (expression instanceof UnaryExpression unary && "-".equals(unary.getOperator()))
    throw new PropertyObservationMetadata.Reject("unchecked signed negation in local SVI");
   super.expr(expression, depth);
  }
 }

 /**
  * Rows identify scalar local handlers that may read or write a variable also
  * accessed by another handler. A false parameter guard makes the selected
  * occurrence inert. Runtime must prove that the queued work is isolated.
  * Message ID zero in the peer column marks a supported local handler.
  */
 public static List<List<Integer>> conditionalLocalSvi(RebecaModel model) {
  List<List<Integer>> rows = new ArrayList<>();
  try {
   var index = new PropertyObservationMetadata.Index(model);
   int actor = 0;
   for (var instance : index.instances.entrySet()) {
    var methods = instance.getValue().getMsgsrvs();
    Map<Integer, PropertyObservationMetadata.Effects> effects = new LinkedHashMap<>();
    for (int i = 0; i < methods.size(); i++) {
     var method = methods.get(i);
     try {
      var access = new TotalLocalEffects(index, instance.getKey(), method);
      access.walk(method.getBlock(), 0);
      if (access.sends.isEmpty() && !access.hasAssertions) {
       effects.put(i + 1, access);
       rows.add(List.of(actor, i + 1, 0, 0, 0));
      }
     } catch (PropertyObservationMetadata.Reject unsupported) {
      // The runtime will decline a queue containing this handler.
     }
    }
    for (var selected : effects.entrySet()) {
     var guard = parameterGuard(methods.get(selected.getKey() - 1));
     if (guard == null) continue;
     var a = selected.getValue();
     for (var peer : effects.entrySet()) {
      var b = peer.getValue();
      if (!Collections.disjoint(a.writes, b.writes) || !Collections.disjoint(a.writes, b.reads) ||
          !Collections.disjoint(a.reads, b.writes))
       rows.add(List.of(actor, selected.getKey(), peer.getKey(), guard.mask(), guard.bound()));
     }
    }
    actor++;
   }
  } catch (PropertyObservationMetadata.Reject unsupported) {
   return List.of();
  }
  return rows.stream().anyMatch(row -> row.get(2) != 0) ? rows : List.of();
 }

 private static Result analyzeChecked(RebecaModel model,PropertyModel property,int width){
   PropertyObservationMetadata.need(!PropertyObservationMetadata.hasModelAnnotations(model),"annotated model");
   if(property!=null){
    JsonObject metadata=PropertyObservationMetadata.audit(model,property);
    PropertyObservationMetadata.need(metadata.get("metadata_supported").getAsBoolean(),"unsupported_model_or_property_metadata");
   }
   boolean capacityOnly=property==null;
   var index=new PropertyObservationMetadata.Index(model);List<String> names=new ArrayList<>(index.instances.keySet());int n=names.size();
   Map<List<String>,Integer> ids=new HashMap<>();Map<Integer,PropertyObservationMetadata.Effects> effects=new HashMap<>();Map<Integer,List<List<String>>> outgoing=new HashMap<>();Map<Integer,Integer> seeds=new HashMap<>();Map<Integer,Object> scalarPrograms=new HashMap<>();
   for(int r=0;r<n;r++){int m=1;for(var method:index.instances.get(names.get(r)).getMsgsrvs()){
    PropertyObservationMetadata.need(m<width,"unmapped_method");
    PropertyObservationMetadata.need(ids.put(List.of(names.get(r),method.getName().toUpperCase(Locale.ROOT)),r*width+m++)==null,"ambiguous_method_identity");
   }}
   Map<List<String>,List<Object>> literals=new HashMap<>();
   Set<List<String>> variablePayloads=new HashSet<>();
   long tokens=0;
   for(int r=0;r<n;r++){
    String name=names.get(r);var actor=index.instances.get(name);int m=1;
    for(var method:actor.getMsgsrvs()){
     var f=new PropertyObservationMetadata.Effects(index,name,method,capacityOnly);f.walk(method.getBlock(),0);int key=r*width+m++;effects.put(key,f);if(!capacityOnly)scalarPrograms.put(key,scalarProgram(method.getBlock()));outgoing.put(key,sends(method.getBlock(),f,false,false,literals,variablePayloads));
    }
    for(var ctor:actor.getConstructors()){
     var f=new PropertyObservationMetadata.Effects(index,name,ctor,capacityOnly);f.walk(ctor.getBlock(),0);
     for(var target:sends(ctor.getBlock(),f,false,true,literals,variablePayloads)){Integer key=ids.get(target);PropertyObservationMetadata.need(key!=null,"unmapped_constructor_message");seeds.merge(key,1,Integer::sum);tokens++;}
    }
   }
   Set<Integer> runtimeTargets=new HashSet<>();
   for(var targets:outgoing.values())for(var target:targets){Integer key=ids.get(target);PropertyObservationMetadata.need(key!=null,"unmapped_runtime_message");runtimeTargets.add(key);}
   for(var entry:outgoing.entrySet())if(entry.getValue().size()>1){
    // Fan-out is admissible only when no runtime handler can activate it.
    PropertyObservationMetadata.need(!runtimeTargets.contains(entry.getKey()),"repeatable_runtime_fanout");
    tokens+=(long)seeds.getOrDefault(entry.getKey(),0)*(entry.getValue().size()-1);
   }
   // Bound every queue under every interleaving, including the intermediate enqueue-before-dequeue phase.
   // Execution dequeues after handler completion, so reserve one extra message per atomic handler.
   long transientBound=tokens+1;
   for(var actor:index.instances.values())PropertyObservationMetadata.need(actor.getQueueSize()!=null&&actor.getQueueSize()>transientBound,"insufficient_queue_margin");
   Result result=new Result();result.tokenBound=tokens;
   if(capacityOnly){
    Set<Integer> reached=new HashSet<>(seeds.keySet());
    Deque<Integer> pending=new ArrayDeque<>(reached);
    while(!pending.isEmpty()){
     int action=pending.removeFirst();
     for(var target:outgoing.get(action)){
      int id=ids.get(target);
      if(reached.add(id))pending.add(id);
     }
    }
    result.reachableActions=reached;
    return result;
   }
   Set<Integer> variableIds=new HashSet<>();
   for(var target:variablePayloads)variableIds.add(ids.get(target));
   for(int r=0;r<n;r++){
    List<Boolean> knownRow=new ArrayList<>(), variableRow=new ArrayList<>();List<List<List<Boolean>>> sendRow=new ArrayList<>(), conflictRow=new ArrayList<>();
    for(int m=0;m<width;m++){
     int a=r*width+m;knownRow.add(effects.containsKey(a));variableRow.add(variableIds.contains(a));List<List<Boolean>> sendActor=new ArrayList<>(),conflictActor=new ArrayList<>();
     for(int j=0;j<n;j++){
      List<Boolean> sendMethod=new ArrayList<>(),conflictMethod=new ArrayList<>();
      for(int k=0;k<width;k++){
       int b=j*width+k;boolean send=false;
       for(var target:outgoing.getOrDefault(a,List.of()))if(ids.get(target)==b)send=true;
       boolean conflict=false;
       if(effects.containsKey(a)&&effects.containsKey(b)&&r==j){
        var x=effects.get(a);var y=effects.get(b);
        conflict=!Collections.disjoint(x.writes,y.writes)||!Collections.disjoint(x.writes,y.reads)||!Collections.disjoint(y.writes,x.reads);
        // Identical total scalar functions commute with themselves, even with overlapping writes.
        // Source-assertion bodies remain conservative; no assertion is assumed or removed.
        // Parameter names alone do not identify functions: different methods may receive different fixed constants.
        if(conflict && variableIds.isEmpty() && a!=b && !x.hasAssertions && !y.hasAssertions && x.params.isEmpty() && y.params.isEmpty() && Objects.equals(scalarPrograms.get(a),scalarPrograms.get(b))){
         conflict=false;if(a<b)result.commutingScalarPairs++;
        }
       }
       sendMethod.add(send);conflictMethod.add(conflict);
      }
      sendActor.add(sendMethod);conflictActor.add(conflictMethod);
     }
     sendRow.add(sendActor);conflictRow.add(conflictActor);
    }
    result.known.add(knownRow);result.variablePayload.add(variableRow);result.sends.add(sendRow);result.conflicts.add(conflictRow);
   }
   return result;
 }
}
